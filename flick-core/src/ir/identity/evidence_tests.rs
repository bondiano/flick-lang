//! Unit and integration tests for Level 1/2/3 dictionary evidence and instance identities.

mod dynamic_and_vectors;
mod explicit_dicts;
mod nested_evidence;
mod quantified_evidence;
mod quantified_norm;
mod witnesses;

use std::collections::BTreeMap;
use std::fmt::Write as _;

use flick_ir::{Dict, Expr, ExprKind, FileId, Item, ItemKind, Lit, Pat, Span, Stmt, TypeInterner};

use crate::iface::{Decl, Entity, Namespace};
use crate::types::Type;

use super::{
    CanonicalEvidence, CanonicalEvidenceNode, CanonicalInstance, CanonicalWitness, DecodeLimits,
    DefId, DefaultMethodEvidence, DictionaryEvidence, DynamicDictRef, EvidenceHash, EvidenceInput,
    EvidenceMode, EvidenceRef, EvidenceScope, InstanceFingerprintInput, InstanceHash, InstanceId,
    InstanceIdentity, InstanceIdentityInput, ModuleIdentity, TypeRelationWitness, canonical_body,
    canonical_dict_evidence, canonical_evidence, decode_canonical, encode_canonical,
    provenance_from_origins,
};

const _: () = {
    const fn assert_send_sync<T: Send + Sync + 'static>() {}
    assert_send_sync::<EvidenceScope>();
    assert_send_sync::<InstanceId>();
    assert_send_sync::<DynamicDictRef>();
    assert_send_sync::<EvidenceMode>();
    assert_send_sync::<TypeRelationWitness>();
    assert_send_sync::<CanonicalWitness>();
    assert_send_sync::<EvidenceInput>();
    assert_send_sync::<CanonicalEvidenceNode>();
    assert_send_sync::<CanonicalEvidence>();
    assert_send_sync::<EvidenceRef>();
    assert_send_sync::<InstanceIdentity>();
    assert_send_sync::<InstanceIdentityInput>();
    assert_send_sync::<DefaultMethodEvidence>();
    assert_send_sync::<InstanceFingerprintInput>();
    assert_send_sync::<CanonicalInstance>();
    assert_send_sync::<DictionaryEvidence>();
};

fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(out, "{byte:02x}").expect("write hex");
    }
    out
}

fn std_provenance(extra: &[(&str, &str)]) -> BTreeMap<String, ModuleIdentity> {
    let mut origins = BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        ("List".to_owned(), "std".to_owned()),
    ]);
    for &(module, package) in extra {
        origins.insert(module.to_owned(), package.to_owned());
    }
    provenance_from_origins(&origins).expect("valid logical provenance")
}

fn def_id(origin: &str, module: &str, ns: Namespace, name: &str, decl: Decl) -> DefId {
    DefId::try_new(
        origin,
        Entity {
            module: module.to_owned(),
            namespace: ns,
            name: name.to_owned(),
        },
        decl,
        None,
    )
    .expect("valid test DefId")
}

fn assert_evidence_round_trip(ev: &CanonicalEvidence) {
    let raw = decode_canonical(ev.bytes(), DecodeLimits::DEFAULT)
        .expect("evidence bytes must decode as strict D04 CBOR");
    assert_eq!(
        encode_canonical(&raw),
        ev.bytes(),
        "evidence CBOR must round-trip byte-for-byte"
    );
    let decoded = CanonicalEvidence::decode(ev.bytes(), DecodeLimits::DEFAULT)
        .expect("evidence frame must decode into CanonicalEvidence");
    assert_eq!(&decoded, ev);
    let wire = ev.hash().to_wire();
    assert_eq!(&wire[..4], &[1, 1, EvidenceHash::DOMAIN_TAG, 1]);
    assert_eq!(EvidenceHash::from_wire(&wire), Ok(ev.hash()));
}

fn assert_instance_round_trip(inst: &CanonicalInstance) {
    let raw = decode_canonical(inst.bytes(), DecodeLimits::DEFAULT)
        .expect("instance bytes must decode as strict D04 CBOR");
    assert_eq!(
        encode_canonical(&raw),
        inst.bytes(),
        "instance CBOR must round-trip byte-for-byte"
    );
    let decoded = CanonicalInstance::decode(inst.bytes(), DecodeLimits::DEFAULT)
        .expect("instance frame must decode into CanonicalInstance");
    assert_eq!(&decoded, inst);
    let wire = inst.hash().to_wire();
    assert_eq!(&wire[..4], &[1, 1, InstanceHash::DOMAIN_TAG, 1]);
    assert_eq!(InstanceHash::from_wire(&wire), Ok(inst.hash()));
}

fn sample_complex_dict(given: &str, opened: &str, field: &str, labels: &[&str]) -> Dict {
    Dict::Instance {
        module: "App.Dicts".into(),
        name: "Eq Pair".into(),
        args: vec![
            Dict::Given(given.into()),
            Dict::Value {
                module: "App.Dicts".into(),
                name: "named_eq".into(),
            },
            Dict::Opened {
                binder: opened.into(),
                field: "eq".into(),
            },
            Dict::Field(field.into()),
            Dict::Super {
                dict: Box::new(Dict::Structural {
                    class: "Eq".into(),
                    fields: vec![
                        Dict::Primitive {
                            constraint: "Project".into(),
                            labels: labels.iter().map(|s| (*s).to_owned()).collect(),
                        },
                        Dict::Site {
                            place: "App.Dicts:12".into(),
                            definition: "App.Dicts.check".into(),
                        },
                    ],
                }),
                class: "Base".into(),
            },
        ],
    }
}

#[test]
fn every_dict_variant_canonicalizes_independently_of_binder_spelling() {
    let provenance = std_provenance(&[("App.Dicts", "workspace:app")]);
    let scope_a = EvidenceScope::new()
        .with_givens(["$d0", "$d1"])
        .with_locals(["m_open", "gadt_d"]);
    let scope_b = EvidenceScope::new()
        .with_givens(["outer_dict", "inner_dict"])
        .with_locals(["unpacked_mod", "ctor_witness"]);

    let dict_a = sample_complex_dict("$d1", "m_open", "gadt_d", &["z", "a", "m"]);
    let dict_b = sample_complex_dict(
        "inner_dict",
        "unpacked_mod",
        "ctor_witness",
        &["m", "z", "a"],
    );

    let ev_a = canonical_dict_evidence(&dict_a, &scope_a, &provenance).expect("ev_a");
    let ev_b = canonical_dict_evidence(&dict_b, &scope_b, &provenance).expect("ev_b");
    assert_evidence_round_trip(&ev_a);
    assert_evidence_round_trip(&ev_b);
    assert_eq!(ev_a.bytes(), ev_b.bytes());
    assert_eq!(ev_a.hash(), ev_b.hash());
    assert_eq!(ev_a.mode(), EvidenceMode::Parameterized);

    let dict_outer = sample_complex_dict("$d0", "m_open", "gadt_d", &["a", "m", "z"]);
    let ev_outer = canonical_dict_evidence(&dict_outer, &scope_a, &provenance).expect("ev_outer");
    assert_ne!(ev_a.hash(), ev_outer.hash());
}

#[test]
fn rich_evidence_canonicalizes_independently_of_interner_order_and_type_var_spelling() {
    let provenance = std_provenance(&[("App.Dicts", "workspace:app")]);
    let eq_class = def_id("std", "Prelude", Namespace::Type, "Eq", Decl::Class);

    let mut interner_a = TypeInterner::new();
    let _ = interner_a.named("Prelude", "String", vec![]);
    let _ = interner_a.named("Prelude", "Bool", vec![]);
    let int_a = interner_a.named("Prelude", "Int", vec![]);

    let mut interner_b = TypeInterner::new();
    let int_b = interner_b.named("Prelude", "Int", vec![]);
    let _ = interner_b.named("Prelude", "Bool", vec![]);
    let _ = interner_b.named("Prelude", "String", vec![]);
    assert_eq!(int_a, int_b);

    let scope_a = EvidenceScope::new()
        .with_givens(["$d0", "$d1"])
        .with_locals(["m_open", "gadt_d"])
        .with_type_vars(["a", "b"]);
    let scope_b = EvidenceScope::new()
        .with_givens(["outer_dict", "inner_dict"])
        .with_locals(["unpacked_mod", "ctor_witness"])
        .with_type_vars(["lhs", "rhs"]);

    let dict_a = sample_complex_dict("$d1", "m_open", "gadt_d", &["z", "a"]);
    let dict_b = sample_complex_dict("inner_dict", "unpacked_mod", "ctor_witness", &["a", "z"]);

    let make_rich = |t0: &str, t1: &str, d: &Dict| EvidenceInput::Instance {
        module: "App.Dicts".into(),
        name: "Eq Pair".into(),
        class: Some(eq_class.clone()),
        type_args: vec![Type::Tuple(vec![
            Type::Var(t0.into()),
            Type::Var(t1.into()),
        ])],
        substitutions: vec![Type::Var(t0.into()), Type::Var(t1.into())],
        witnesses: vec![TypeRelationWitness::TypeEq {
            lhs: Type::Var(t0.into()),
            rhs: Type::con("Prelude", "Int"),
        }],
        args: vec![EvidenceInput::from_dict(d)],
    };

    let canon_a =
        canonical_evidence(&make_rich("a", "b", &dict_a), &scope_a, &provenance).expect("rich_a");
    let canon_b = canonical_evidence(&make_rich("lhs", "rhs", &dict_b), &scope_b, &provenance)
        .expect("rich_b");
    assert_evidence_round_trip(&canon_a);
    assert_eq!(canon_a.bytes(), canon_b.bytes());
    assert_eq!(canon_a.hash(), canon_b.hash());
}

#[test]
fn structural_record_normalizes_in_utf16_order_while_tuple_structural_preserves_order() {
    let provenance = std_provenance(&[("App.Rec", "workspace:rec")]);
    let scope = EvidenceScope::new();
    let inst = |name: &str| EvidenceInput::Instance {
        module: "Prelude".into(),
        name: name.into(),
        class: None,
        type_args: vec![],
        substitutions: vec![],
        witnesses: vec![],
        args: vec![],
    };
    let eq_int = inst("Eq Int");
    let eq_str = inst("Eq String");
    let eq_bool = inst("Eq Bool");

    // ECMAScript UTF-16 order: "02" < "10" < "2" < "\u{10000}" < "\u{E000}"
    let rec_a = EvidenceInput::StructuralRecord {
        class: "Eq".into(),
        fields: vec![
            ("2".into(), eq_int.clone()),
            ("\u{E000}".into(), eq_str.clone()),
            ("10".into(), eq_bool.clone()),
            ("\u{10000}".into(), eq_int.clone()),
            ("02".into(), eq_str.clone()),
        ],
    };
    let rec_b = EvidenceInput::StructuralRecord {
        class: "Eq".into(),
        fields: vec![
            ("02".into(), eq_str.clone()),
            ("10".into(), eq_bool),
            ("2".into(), eq_int.clone()),
            ("\u{10000}".into(), eq_int.clone()),
            ("\u{E000}".into(), eq_str.clone()),
        ],
    };
    let canon_a = canonical_evidence(&rec_a, &scope, &provenance).expect("rec_a");
    let canon_b = canonical_evidence(&rec_b, &scope, &provenance).expect("rec_b");
    assert_evidence_round_trip(&canon_a);
    assert_eq!(canon_a.bytes(), canon_b.bytes());
    let CanonicalEvidenceNode::StructuralRecord { fields, .. } = canon_a.node() else {
        panic!("expected StructuralRecord");
    };
    let ordered_keys: Vec<&str> = fields.iter().map(|(k, _)| k.as_str()).collect();
    assert_eq!(ordered_keys, vec!["02", "10", "2", "\u{10000}", "\u{E000}"]);

    let tup_ab = EvidenceInput::Structural {
        class: "Eq".into(),
        fields: vec![eq_int.clone(), eq_str.clone()],
    };
    let tup_ba = EvidenceInput::Structural {
        class: "Eq".into(),
        fields: vec![eq_str, eq_int],
    };
    assert_ne!(
        canonical_evidence(&tup_ab, &scope, &provenance)
            .expect("tup_ab")
            .hash(),
        canonical_evidence(&tup_ba, &scope, &provenance)
            .expect("tup_ba")
            .hash(),
    );
}

#[test]
fn body_hash_shares_canonical_evidence_encoder_for_dict_labels_and_binders() {
    let origins = BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        ("App.Rec".to_owned(), "workspace:rec".to_owned()),
    ]);
    let span = Span::new(FileId::new(0), 0, 0);
    let make_body_item = |dict_param: &str, labels: &[&str]| Item {
        kind: ItemKind::Value {
            name: "proj".into(),
            type_params: vec![],
            dicts: vec![],
            dict_constraints: vec![],
            ty: None,
            inline: None,
            optimize: None,
            body: Expr::new(
                ExprKind::Abstract(
                    vec![dict_param.into()],
                    Box::new(Expr::new(
                        ExprKind::Block(
                            vec![Stmt::let_bind(
                                Pat::Bind("unused".into()),
                                Expr::new(ExprKind::Lit(Lit::Int(0)), span),
                            )],
                            Box::new(Expr::new(
                                ExprKind::Dicts(
                                    Box::new(Expr::new(
                                        ExprKind::Method {
                                            dict: Dict::Given(dict_param.into()),
                                            name: "project".into(),
                                            type_args: vec![],
                                        },
                                        span,
                                    )),
                                    vec![Dict::Primitive {
                                        constraint: "Project".into(),
                                        labels: labels.iter().map(|s| (*s).to_owned()).collect(),
                                    }],
                                ),
                                span,
                            )),
                        ),
                        span,
                    )),
                ),
                span,
            ),
        },
        span,
    };

    let body_1 = canonical_body(
        &make_body_item("$d0", &["2", "\u{E000}", "02", "\u{10000}"]),
        &origins,
    )
    .expect("body_1");
    let body_2 = canonical_body(
        &make_body_item("dict_param", &["02", "2", "\u{10000}", "\u{E000}"]),
        &origins,
    )
    .expect("body_2");
    assert_eq!(body_1.bytes(), body_2.bytes());
    assert_eq!(body_1.hash(), body_2.hash());
}
