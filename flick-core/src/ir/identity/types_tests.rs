//! Unit tests for canonical type scheme, row, qualifier, and interface encoding.

mod defs;
mod erasure;
mod policy;
mod sensitivity;

use crate::iface::Namespace;
use crate::ir::tests::check_text;
use crate::types::{
    ArrowStage, Atom, Binder, Effects, Elem, Elided, Kind, Ownership, ParamName, Row, Scope, Type,
};

use super::{
    CanonicalInterface, CanonicalType, CborValue, DecodeLimits, InterfaceHash, NonCanonical,
    TypeHash, canonical_type, decode_canonical, decode_frame, encode_canonical,
};

const _: () = {
    const fn assert_send_sync<T: Send + Sync + 'static>() {}
    assert_send_sync::<NonCanonical>();
    assert_send_sync::<CanonicalType>();
    assert_send_sync::<CanonicalInterface>();
};

fn int_ty() -> Type {
    Type::con("Prelude", "Int")
}

fn str_ty() -> Type {
    Type::con("Prelude", "String")
}

fn bool_ty() -> Type {
    Type::con("Prelude", "Bool")
}

fn unit_ty() -> Type {
    Type::con("Prelude", "Unit")
}

fn binder(name: &str, kind: Kind) -> Binder {
    Binder::with_ownership(name.into(), kind, Ownership::Unrestricted)
}

fn assert_type_round_trip(ct: &CanonicalType) {
    let decoded = decode_canonical(ct.bytes(), DecodeLimits::DEFAULT)
        .expect("canonical type bytes must decode as strict D04 CBOR");
    assert_eq!(encode_canonical(&decoded), ct.bytes());
    let frame = decode_frame(
        ct.bytes(),
        TypeHash::DOMAIN,
        TypeHash::SCHEMA,
        DecodeLimits::DEFAULT,
    )
    .expect("canonical type frame must match flick:type:v1 schema 1");
    assert_eq!(frame.schema, 1);

    let iface_decoded = decode_canonical(ct.interface_bytes(), DecodeLimits::DEFAULT)
        .expect("canonical interface bytes must decode as strict D04 CBOR");
    assert_eq!(encode_canonical(&iface_decoded), ct.interface_bytes());
    let iface_frame = decode_frame(
        ct.interface_bytes(),
        InterfaceHash::DOMAIN,
        InterfaceHash::SCHEMA,
        DecodeLimits::DEFAULT,
    )
    .expect("canonical interface frame must match flick:interface:v1 schema 1");
    assert_eq!(iface_frame.schema, 1);
    assert_eq!(ct.to_interface().hash(), ct.interface_hash());
    assert_eq!(ct.to_interface().bytes(), ct.interface_bytes());
}

fn assert_iface_round_trip(ci: &CanonicalInterface) {
    let decoded = decode_canonical(ci.bytes(), DecodeLimits::DEFAULT)
        .expect("canonical interface bytes must decode as strict D04 CBOR");
    assert_eq!(encode_canonical(&decoded), ci.bytes());
    let frame = decode_frame(
        ci.bytes(),
        InterfaceHash::DOMAIN,
        InterfaceHash::SCHEMA,
        DecodeLimits::DEFAULT,
    )
    .expect("canonical interface frame must match flick:interface:v1 schema 1");
    assert_eq!(frame.schema, 1);
}

fn assert_same_type(left: &Type, right: &Type) {
    let a = canonical_type(left).expect("left type must canonicalize");
    let b = canonical_type(right).expect("right type must canonicalize");
    assert_type_round_trip(&a);
    assert_type_round_trip(&b);
    assert_eq!(a.bytes(), b.bytes(), "expected identical canonical bytes");
    assert_eq!(a.hash(), b.hash(), "expected identical TypeHash");
    assert_eq!(
        a.interface_hash(),
        b.interface_hash(),
        "expected identical InterfaceHash"
    );
}

fn assert_distinct_type(left: &Type, right: &Type) {
    let a = canonical_type(left).expect("left type must canonicalize");
    let b = canonical_type(right).expect("right type must canonicalize");
    assert_type_round_trip(&a);
    assert_type_round_trip(&b);
    assert_ne!(a.bytes(), b.bytes(), "expected distinct canonical bytes");
    assert_ne!(a.hash(), b.hash(), "expected distinct TypeHash");
    assert_ne!(
        a.interface_hash(),
        b.interface_hash(),
        "expected distinct InterfaceHash"
    );
}

#[test]
fn alpha_renames_type_row_region_and_higher_rank_binders_identically() {
    let build = |a: &str, r: &str, s: &str, inner: &str| {
        let eff = Effects::new(
            Type::Row(Row {
                entries: vec![(Elem::named("App.Db"), Type::con("App", "Db"))],
                tail: Some(Box::new(Type::Var(r.into()))),
                ..Row::default()
            }),
            Type::empty_row(),
        );
        let cap_row = Type::Row(Row {
            entries: vec![(Elem::Capture(Atom::Var(s.into())), Type::Var(s.into()))],
            tail: None,
            ..Row::default()
        });
        let inner_rank = Type::Forall {
            vars: vec![binder(inner, Kind::Type)],
            constraints: vec![],
            body: Box::new(Type::pure_fun(
                Type::Var(inner.into()),
                Type::Tuple(vec![Type::Var(a.into()), Type::Var(inner.into())]),
            )),
        };
        Type::Forall {
            vars: vec![
                binder(a, Kind::Type),
                binder(r, Kind::ServiceRow),
                binder(s, Kind::Region),
            ],
            constraints: vec![Type::app(Type::con("Prelude", "Show"), Type::Var(a.into()))],
            body: Box::new(Type::Fun {
                param_name: ParamName::none(),
                param: Box::new(inner_rank),
                effects: Some(Box::new(eff)),
                stage: ArrowStage::Pure,
                result: Box::new(Type::Captured {
                    ty: Box::new(Type::pure_fun(Type::Var(a.into()), Type::Var(a.into()))),
                    captures: Box::new(cap_row),
                    value: false,
                    elided: Elided(false),
                }),
            }),
        }
    };
    let original = build("a", "r", "s", "b");
    let renamed = build("elem", "effs", "reg", "local");
    let shadowed = build("a", "r", "s", "a");
    assert_same_type(&original, &renamed);
    assert_distinct_type(&original, &shadowed);
}

#[test]
fn record_fields_sort_strictly_by_utf16_including_numeric_and_supplementary_labels() {
    let make_record = |fields: &[(&str, Type)]| Type::Forall {
        vars: vec![binder("r", Kind::Row(Box::new(Kind::Type)))],
        constraints: vec![],
        body: Box::new(Type::Record(Row {
            entries: fields
                .iter()
                .map(|(label, ty)| (Elem::named(*label), ty.clone()))
                .collect(),
            tail: Some(Box::new(Type::Var("r".into()))),
            ..Row::default()
        })),
    };

    let order_a = make_record(&[
        ("2", int_ty()),
        ("\u{E000}", bool_ty()),
        ("10", str_ty()),
        ("\u{10000}", unit_ty()),
        ("02", int_ty()),
    ]);
    let order_b = make_record(&[
        ("\u{10000}", unit_ty()),
        ("02", int_ty()),
        ("2", int_ty()),
        ("10", str_ty()),
        ("\u{E000}", bool_ty()),
    ]);
    assert_same_type(&order_a, &order_b);

    let renamed_permuted = Type::Forall {
        vars: vec![binder("tail_fields", Kind::Row(Box::new(Kind::Type)))],
        constraints: vec![],
        body: Box::new(Type::Record(Row {
            entries: vec![
                (Elem::named("10"), str_ty()),
                (Elem::named("2"), int_ty()),
                (Elem::named("02"), int_ty()),
                (Elem::named("\u{E000}"), bool_ty()),
                (Elem::named("\u{10000}"), unit_ty()),
            ],
            tail: Some(Box::new(Type::Var("tail_fields".into()))),
            ..Row::default()
        })),
    };
    assert_same_type(&order_a, &renamed_permuted);

    // Pin exact UTF-16 code-unit order: "02" < "10" < "2" < U+10000 < U+E000.
    let canonical = canonical_type(&order_a).expect("canonical record");
    let frame = decode_frame(
        canonical.bytes(),
        TypeHash::DOMAIN,
        TypeHash::SCHEMA,
        DecodeLimits::DEFAULT,
    )
    .expect("valid frame");
    let forall_items = frame.payload.as_array().expect("forall array");
    let record_items = forall_items[3].as_array().expect("record array");
    assert_eq!(record_items[0], CborValue::Unsigned(11));
    let fields = record_items[1].as_array().expect("field list");
    let labels: Vec<&str> = fields
        .iter()
        .map(|entry| {
            let pair = entry.as_array().expect("entry pair");
            let elem = pair[0].as_array().expect("elem node");
            assert_eq!(elem[0], CborValue::Unsigned(0));
            elem[1].as_str().expect("field label")
        })
        .collect();
    assert_eq!(labels, vec!["02", "10", "2", "\u{10000}", "\u{E000}"]);
}

#[test]
fn normalizes_capture_rows_and_commutative_unions_after_de_bruijn() {
    let cap_a = Type::Forall {
        vars: vec![binder("a", Kind::Region), binder("b", Kind::Region)],
        constraints: vec![],
        body: Box::new(Type::Captured {
            ty: Box::new(int_ty()),
            captures: Box::new(Type::Row(Row {
                entries: vec![
                    (Elem::Capture(Atom::Var("a".into())), Type::Var("a".into())),
                    (Elem::Capture(Atom::Var("b".into())), Type::Var("b".into())),
                ],
                tail: None,
                ..Row::default()
            })),
            value: false,
            elided: Elided(false),
        }),
    };
    let cap_b = Type::Forall {
        vars: vec![binder("z", Kind::Region), binder("m", Kind::Region)],
        constraints: vec![],
        body: Box::new(Type::Captured {
            ty: Box::new(int_ty()),
            captures: Box::new(Type::Row(Row {
                entries: vec![
                    (Elem::Capture(Atom::Var("m".into())), Type::Var("m".into())),
                    (Elem::Capture(Atom::Var("z".into())), Type::Var("z".into())),
                ],
                tail: None,
                ..Row::default()
            })),
            value: false,
            elided: Elided(false),
        }),
    };
    assert_same_type(&cap_a, &cap_b);

    let union_scheme = |row: Type| Type::Forall {
        vars: vec![
            binder("r", Kind::ServiceRow),
            binder("s", Kind::ServiceRow),
            binder("t", Kind::ServiceRow),
        ],
        constraints: vec![],
        body: Box::new(Type::Fun {
            param_name: ParamName::none(),
            param: Box::new(unit_ty()),
            effects: Some(Box::new(Effects::new(row, Type::empty_row()))),
            stage: ArrowStage::Pure,
            result: Box::new(unit_ty()),
        }),
    };
    let r = Type::Var("r".into());
    let s = Type::Var("s".into());
    let t = Type::Var("t".into());
    let left_assoc = Type::Union(
        Box::new(Type::Union(Box::new(r.clone()), Box::new(s.clone()))),
        Box::new(t.clone()),
    );
    let right_reordered = Type::Union(
        Box::new(t),
        Box::new(Type::Union(
            Box::new(Type::Union(Box::new(s), Box::new(Type::empty_row()))),
            Box::new(Type::Union(Box::new(r.clone()), Box::new(r))),
        )),
    );
    assert_same_type(&union_scheme(left_assoc), &union_scheme(right_reordered));
}

#[test]
fn normalizes_nested_without_gone_after_de_bruijn() {
    let without_a = Type::Forall {
        vars: vec![
            binder("s1", Kind::Service),
            binder("s2", Kind::Service),
            binder("r", Kind::ServiceRow),
        ],
        constraints: vec![],
        body: Box::new(Type::Without {
            row: Box::new(Type::Without {
                row: Box::new(Type::Var("r".into())),
                gone: vec![
                    Elem::Service(Atom::Var("s2".into())),
                    Elem::Provided(Box::new(Elem::named("App.Db"))),
                    Elem::Live,
                ],
            }),
            gone: vec![Elem::Service(Atom::Var("s1".into())), Elem::ProvidedAny],
        }),
    };
    let without_b = Type::Forall {
        vars: vec![
            binder("z", Kind::Service),
            binder("a", Kind::Service),
            binder("tail", Kind::ServiceRow),
        ],
        constraints: vec![],
        body: Box::new(Type::Without {
            row: Box::new(Type::Var("tail".into())),
            gone: vec![
                Elem::ProvidedAny,
                Elem::Service(Atom::Var("z".into())),
                Elem::Live,
                Elem::Provided(Box::new(Elem::named("App.Db"))),
                Elem::Service(Atom::Var("a".into())),
                Elem::Live,
            ],
        }),
    };
    assert_same_type(&without_a, &without_b);
}

#[test]
fn excludes_presentation_only_written_elided_scope_and_span_fields() {
    let source = "\
module WrittenProbe exposing (..)

service Db =
  read : Int ->{} Int

first : Int ->{Db} Int
let first x = Db.read x

// extra comment padding so the second signature sits at a distinct byte offset
second : Int ->{Db} Int
let second x = Db.read x
";
    let (_, interface) = check_text("WrittenProbe", source).expect("checked probe");
    let first_ty = interface
        .find(Namespace::Value, "first")
        .and_then(|e| e.scheme.as_ref())
        .expect("first scheme");
    let second_ty = interface
        .find(Namespace::Value, "second")
        .and_then(|e| e.scheme.as_ref())
        .expect("second scheme");
    if let (
        Type::Fun {
            effects: Some(e1), ..
        },
        Type::Fun {
            effects: Some(e2), ..
        },
    ) = (first_ty, second_ty)
    {
        assert!(e1.written.0.is_some(), "expected source span on first");
        assert!(e2.written.0.is_some(), "expected source span on second");
        assert_ne!(
            e1.written.get().map(|(s, _)| s),
            e2.written.get().map(|(s, _)| s),
            "expected distinct source spans"
        );
    }
    assert_same_type(first_ty, second_ty);

    let make_captured = |elided: bool| Type::Fun {
        param_name: ParamName::none(),
        param: Box::new(Type::Captured {
            ty: Box::new(int_ty()),
            captures: Box::new(Type::empty_row()),
            value: false,
            elided: Elided(elided),
        }),
        effects: None,
        stage: ArrowStage::Pure,
        result: Box::new(Type::Exists {
            scope: Scope::default(),
            binder: "K".into(),
            contract: Box::new(Type::con("App", "Sig")),
            body: Box::new(Type::con("$exists:K", "Token")),
        }),
    };
    assert_same_type(&make_captured(false), &make_captured(true));
}
