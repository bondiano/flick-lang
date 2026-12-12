//! Tests for dynamic vs static dictionary separation, error/negative rejections, and published
//! golden evidence-tree vectors.

use std::collections::BTreeMap;

use flick_ir::{Dict, Expr, ExprKind, FileId, InstanceInfo, Lit, Span};

use crate::iface::{Decl, Namespace};
use crate::types::{MetaOccurrence, Type};

use super::{assert_evidence_round_trip, assert_instance_round_trip, def_id, hex, std_provenance};
use crate::ir::identity::{
    CanonicalEvidence, CanonicalInstance, CborError, CborValue, DecodeLimits, DictionaryEvidence,
    DynamicDictRef, EvidenceHash, EvidenceInput, EvidenceMode, EvidenceScope,
    ExplicitDictionaryInput, FrameError, InstanceFingerprintInput, InstanceHash,
    InstanceIdentityInput, InstanceItemInput, NonCanonical, SemanticRef, TypeHash,
    TypeRelationWitness, canonical_dict_evidence, canonical_evidence,
    canonical_explicit_dictionary, canonical_instance_fingerprint, canonical_instance_item,
    encode_frame, provenance_from_origins,
};

#[test]
fn dynamic_dictionary_parameters_stay_strictly_distinct_from_resolved_static_dictionaries() {
    let provenance = std_provenance(&[("App.Dyn", "workspace:dyn")]);
    let scope = EvidenceScope::new()
        .with_givens(["dEq"])
        .with_locals(["opened_mod", "gadt_eq"]);

    let dyn_given = canonical_dict_evidence(&Dict::Given("dEq".into()), &scope, &provenance)
        .expect("dyn_given");
    let dyn_field = canonical_dict_evidence(&Dict::Field("gadt_eq".into()), &scope, &provenance)
        .expect("dyn_field");
    let dyn_opened = canonical_dict_evidence(
        &Dict::Opened {
            binder: "opened_mod".into(),
            field: "eq".into(),
        },
        &scope,
        &provenance,
    )
    .expect("dyn_opened");
    let static_inst = canonical_dict_evidence(
        &Dict::Instance {
            module: "Prelude".into(),
            name: "Eq Int".into(),
            args: vec![],
        },
        &scope,
        &provenance,
    )
    .expect("static_inst");
    let static_val = canonical_dict_evidence(
        &Dict::Value {
            module: "App.Dyn".into(),
            name: "eq_int".into(),
        },
        &scope,
        &provenance,
    )
    .expect("static_val");

    for ev in [
        &dyn_given,
        &dyn_field,
        &dyn_opened,
        &static_inst,
        &static_val,
    ] {
        assert_evidence_round_trip(ev);
    }

    assert_eq!(dyn_given.dynamic_ref(), Some(DynamicDictRef::Given(0)));
    assert_eq!(dyn_field.dynamic_ref(), Some(DynamicDictRef::Field(0)));
    assert_eq!(
        dyn_opened.dynamic_ref(),
        Some(DynamicDictRef::Opened {
            binder: 1,
            field: "eq".into(),
        })
    );
    assert!(static_inst.is_fully_static() && static_val.is_fully_static());
    assert_eq!(static_inst.dynamic_ref(), None);

    let all = [
        dyn_given.hash(),
        dyn_field.hash(),
        dyn_opened.hash(),
        static_inst.hash(),
        static_val.hash(),
    ];
    for i in 0..all.len() {
        for j in (i + 1)..all.len() {
            assert_ne!(all[i], all[j], "hashes at ({i}, {j}) must be distinct");
        }
    }

    let sup_dyn = canonical_dict_evidence(
        &Dict::Super {
            dict: Box::new(Dict::Given("dEq".into())),
            class: "Eq".into(),
        },
        &scope,
        &provenance,
    )
    .expect("sup_dyn");
    let sup_static = canonical_dict_evidence(
        &Dict::Super {
            dict: Box::new(Dict::Instance {
                module: "Prelude".into(),
                name: "Ord Int".into(),
                args: vec![],
            }),
            class: "Eq".into(),
        },
        &scope,
        &provenance,
    )
    .expect("sup_static");
    assert_eq!(sup_dyn.mode(), EvidenceMode::Parameterized);
    assert_eq!(sup_static.mode(), EvidenceMode::Static);
    assert_ne!(sup_dyn.hash(), sup_static.hash());

    let runtime = DictionaryEvidence::Runtime(DynamicDictRef::Given(0));
    assert!(runtime.is_runtime() && !runtime.is_static());
    assert_eq!(runtime.declaration(), None);
    assert_eq!(runtime.implementation(), None);
}

#[test]
fn rejects_error_dict_and_unbound_binders() {
    let provenance = std_provenance(&[("App.Err", "workspace:err")]);
    let scope = EvidenceScope::new().with_givens(["d0"]).with_locals(["l0"]);

    for bad in [
        Dict::Error,
        Dict::Instance {
            module: "Prelude".into(),
            name: "Eq (List a)".into(),
            args: vec![Dict::Error],
        },
        Dict::Super {
            dict: Box::new(Dict::Error),
            class: "Eq".into(),
        },
        Dict::Structural {
            class: "Eq".into(),
            fields: vec![Dict::Error],
        },
    ] {
        assert_eq!(
            canonical_dict_evidence(&bad, &scope, &provenance),
            Err(NonCanonical::ErrorDict)
        );
    }

    assert_eq!(
        canonical_evidence(
            &EvidenceInput::StructuralRecord {
                class: "Eq".into(),
                fields: vec![("a".into(), EvidenceInput::Error)],
            },
            &scope,
            &provenance,
        ),
        Err(NonCanonical::ErrorDict)
    );

    let bad_info = InstanceInfo {
        module: "App.Err".into(),
        name: "Ord Int".into(),
        class: ("Prelude".into(), "Ord".into()),
        span: (0, 0),
        context: vec![],
        supers: vec![("Eq".into(), Dict::Error)],
        derived: None,
        defaults: vec![],
        generic: None,
        enumerates: None,
    };
    let empty_supers = BTreeMap::new();
    assert_eq!(
        canonical_instance_item(
            &InstanceItemInput {
                info: &bad_info,
                methods: &[],
                type_params: &[],
                head_type_args: &[],
                applied_args: vec![],
                resolved_supers: &empty_supers,
            },
            &provenance,
        ),
        Err(NonCanonical::ErrorDict)
    );

    assert_eq!(
        canonical_dict_evidence(&Dict::Given("missing".into()), &scope, &provenance),
        Err(NonCanonical::UnboundBinder("missing".into()))
    );
    assert_eq!(
        canonical_dict_evidence(&Dict::Field("missing_field".into()), &scope, &provenance),
        Err(NonCanonical::UnboundBinder("missing_field".into()))
    );
    assert_eq!(
        canonical_dict_evidence(
            &Dict::Opened {
                binder: "missing_mod".into(),
                field: "eq".into(),
            },
            &scope,
            &provenance,
        ),
        Err(NonCanonical::UnboundBinder("missing_mod".into()))
    );
}

#[test]
fn rejects_non_canonical_types_and_missing_provenance() {
    let provenance = std_provenance(&[("App.Err", "workspace:err")]);
    let scope = EvidenceScope::new().with_givens(["d0"]).with_locals(["l0"]);

    for (bad_ty, expected) in [
        (
            Type::Meta(MetaOccurrence::legacy(0)),
            NonCanonical::UnresolvedMeta,
        ),
        (Type::Skolem(1), NonCanonical::Skolem),
        (Type::Error, NonCanonical::Error),
    ] {
        let input = EvidenceInput::Instance {
            module: "Prelude".into(),
            name: "Eq Int".into(),
            class: None,
            type_args: vec![bad_ty.clone()],
            substitutions: vec![],
            witnesses: vec![],
            args: vec![],
        };
        assert_eq!(
            canonical_evidence(&input, &scope, &provenance),
            Err(expected.clone())
        );

        let witness_input = EvidenceInput::Instance {
            module: "Prelude".into(),
            name: "Eq Int".into(),
            class: None,
            type_args: vec![],
            substitutions: vec![],
            witnesses: vec![TypeRelationWitness::TypeEq {
                lhs: bad_ty,
                rhs: Type::con("Prelude", "Int"),
            }],
            args: vec![],
        };
        assert_eq!(
            canonical_evidence(&witness_input, &scope, &provenance),
            Err(expected)
        );
    }

    assert_eq!(
        canonical_dict_evidence(
            &Dict::Instance {
                module: "Unknown.Mod".into(),
                name: "Eq T".into(),
                args: vec![],
            },
            &scope,
            &provenance,
        ),
        Err(NonCanonical::MissingProvenance("Unknown.Mod".into()))
    );
    let bad_origins = BTreeMap::from([("App".to_owned(), "/home/dev/repo".to_owned())]);
    assert!(matches!(
        provenance_from_origins(&bad_origins),
        Err(NonCanonical::InvalidIdentity(_))
    ));

    let dup_rec = EvidenceInput::StructuralRecord {
        class: "Eq".into(),
        fields: vec![
            ("a".into(), EvidenceInput::Given("d0".into())),
            ("a".into(), EvidenceInput::Given("d0".into())),
        ],
    };
    assert!(matches!(
        canonical_evidence(&dup_rec, &scope, &provenance),
        Err(NonCanonical::InvalidIdentity(_))
    ));
}

#[test]
fn rejects_corrupt_wire_frames() {
    let provenance = std_provenance(&[("App.Err", "workspace:err")]);

    let unsorted_prim = encode_frame(
        EvidenceHash::DOMAIN,
        EvidenceHash::SCHEMA,
        &CborValue::Array(vec![
            CborValue::Unsigned(7),
            CborValue::Text("Project".into()),
            CborValue::Array(vec![
                CborValue::Text("z".into()),
                CborValue::Text("a".into()),
            ]),
        ]),
    )
    .expect("frame");
    assert!(matches!(
        CanonicalEvidence::decode(&unsorted_prim, DecodeLimits::DEFAULT),
        Err(FrameError::Cbor(CborError::InvalidSemanticValue(_)))
    ));

    let wrong_schema = encode_frame(
        EvidenceHash::DOMAIN,
        2,
        &CborValue::Array(vec![CborValue::Unsigned(1), CborValue::Unsigned(0)]),
    )
    .expect("frame");
    assert!(matches!(
        CanonicalEvidence::decode(&wrong_schema, DecodeLimits::DEFAULT),
        Err(FrameError::UnknownSchema { found: 2, .. })
    ));

    let wrong_domain = encode_frame(
        "flick:body:v1",
        1,
        &CborValue::Array(vec![CborValue::Unsigned(1), CborValue::Unsigned(0)]),
    )
    .expect("frame");
    assert!(matches!(
        CanonicalEvidence::decode(&wrong_domain, DecodeLimits::DEFAULT),
        Err(FrameError::UnknownDomain { .. })
    ));

    let wrong_method_ref = TypeHash::from_payload(b"not-a-body");
    let bad_instance = encode_frame(
        InstanceHash::DOMAIN,
        InstanceHash::SCHEMA,
        &CborValue::Array(vec![
            CborValue::Array(vec![
                CborValue::Unsigned(1),
                CborValue::Null,
                CborValue::Null,
                CborValue::Array(vec![]),
            ]),
            CborValue::Unsigned(0),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![CborValue::Array(vec![
                CborValue::Text("eq".into()),
                CborValue::semantic_ref(SemanticRef::from(wrong_method_ref)),
            ])]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Null,
        ]),
    )
    .expect("frame");
    assert!(matches!(
        CanonicalInstance::decode(&bad_instance, DecodeLimits::DEFAULT),
        Err(FrameError::Cbor(CborError::InvalidReference(_)))
    ));

    let valid_fp = canonical_instance_fingerprint(
        &InstanceFingerprintInput {
            identity: InstanceIdentityInput::ExplicitDictionary {
                def_id: None,
                class: None,
                type_args: vec![],
            },
            type_vars: vec![],
            context_arity: 0,
            applied_args: vec![],
            supers: vec![],
            methods: vec![],
            defaults: vec![],
            derived_fields: vec![],
            enumerates: None,
        },
        &provenance,
    )
    .expect("valid_fp");
    assert_instance_round_trip(&valid_fp);
}

#[test]
fn published_evidence_golden_vectors() {
    let provenance = std_provenance(&[("App.Custom", "workspace:vectors")]);
    let scope = EvidenceScope::new().with_givens(["$d0"]);

    let v1 = canonical_dict_evidence(
        &Dict::Instance {
            module: "Prelude".into(),
            name: "Eq Int".into(),
            args: vec![],
        },
        &scope,
        &provenance,
    )
    .expect("v1");
    assert_evidence_round_trip(&v1);
    assert_eq!(
        hex(v1.bytes()),
        "8371666c69636b3a65766964656e63653a76310187008282008263737464675072656c75646566457120496e74f680808080"
    );
    assert_eq!(
        hex(v1.hash().as_bytes()),
        "7b1d3bad2c4e2ce3d3e64a40e5567d8b0fed22678e94cb405521d0d8d904b1bc"
    );

    let v2 = canonical_dict_evidence(&Dict::Given("$d0".into()), &scope, &provenance).expect("v2");
    assert_evidence_round_trip(&v2);
    assert_eq!(
        hex(v2.bytes()),
        "8371666c69636b3a65766964656e63653a763101820100"
    );
    assert_eq!(
        hex(v2.hash().as_bytes()),
        "a30bb35ecd36801a969f94ccdb38f9d04c1c49edb34ebd219860b5dd4948ccf2"
    );

    let v3 = canonical_dict_evidence(
        &Dict::Instance {
            module: "List".into(),
            name: "Eq (List a)".into(),
            args: vec![Dict::Instance {
                module: "Prelude".into(),
                name: "Eq Int".into(),
                args: vec![],
            }],
        },
        &scope,
        &provenance,
    )
    .expect("v3");
    assert_evidence_round_trip(&v3);
    assert_eq!(
        hex(v3.bytes()),
        "8371666c69636b3a65766964656e63653a76310187008282008263737464644c6973746b457120284c697374206129f68080808187008282008263737464675072656c75646566457120496e74f680808080"
    );
    assert_eq!(
        hex(v3.hash().as_bytes()),
        "4e5d5b8cc4324897384d713dbe226e504e4c8cd111370b65da5183e921e57f3a"
    );

    let v4 = canonical_dict_evidence(
        &Dict::Instance {
            module: "List".into(),
            name: "Eq (List a)".into(),
            args: vec![Dict::Value {
                module: "App.Custom".into(),
                name: "eq_int_alt".into(),
            }],
        },
        &scope,
        &provenance,
    )
    .expect("v4");
    assert_evidence_round_trip(&v4);
    assert_eq!(
        hex(v4.bytes()),
        "8371666c69636b3a65766964656e63653a76310187008282008263737464644c6973746b457120284c697374206129f68080808184028671776f726b73706163653a766563746f72736a4170702e437573746f6d006a65715f696e745f616c7400f68080"
    );
    assert_eq!(
        hex(v4.hash().as_bytes()),
        "b31e59b29f1bf01624d51f92762a3adbdf59dd45a3a4b09bbe24b72f876f24ed"
    );
    assert_ne!(v3.hash(), v4.hash());
}

#[test]
fn published_instance_golden_vectors() {
    let provenance = std_provenance(&[("App.Custom", "workspace:vectors")]);
    let span = Span::new(FileId::new(0), 0, 0);
    let tag_class = def_id(
        "workspace:vectors",
        "App.Custom",
        Namespace::Type,
        "Tag",
        Decl::Class,
    );
    let empty_supers = BTreeMap::new();
    let dict_body = |n: i32| {
        Expr::new(
            ExprKind::Dictionary(vec![(
                "tag".into(),
                Expr::new(ExprKind::Lit(Lit::Int(n)), span),
            )]),
            span,
        )
    };
    let inst_7 = canonical_explicit_dictionary(
        &ExplicitDictionaryInput {
            def_id: None,
            class: Some(tag_class.clone()),
            type_args: &[Type::con("Prelude", "Int")],
            type_params: &[],
            dicts: &[],
            body: &dict_body(7),
            resolved_supers: &empty_supers,
        },
        &provenance,
    )
    .expect("inst_7");
    let inst_8 = canonical_explicit_dictionary(
        &ExplicitDictionaryInput {
            def_id: None,
            class: Some(tag_class),
            type_args: &[Type::con("Prelude", "Int")],
            type_params: &[],
            dicts: &[],
            body: &dict_body(8),
            resolved_supers: &empty_supers,
        },
        &provenance,
    )
    .expect("inst_8");
    assert_instance_round_trip(&inst_7);
    assert_instance_round_trip(&inst_8);
    assert_ne!(inst_7.hash(), inst_8.hash());
    assert_eq!(
        hex(inst_7.bytes()),
        "8371666c69636b3a696e7374616e63653a763101888401f68671776f726b73706163653a766563746f72736a4170702e437573746f6d01635461670ef6818300820182008263737464675072656c75646563496e74008080818263746167582401010401f4881b98a03efa6e0d424f1df79ed185aa4a303dab3de7d7031a10e92fadadfe8080f6"
    );
    assert_eq!(
        hex(inst_7.hash().as_bytes()),
        "3af4feb8b25f8c4d80a9fae5c196575a36c6c9d29fb3347ff63ec8a59fd86261"
    );
    assert_eq!(
        hex(inst_8.bytes()),
        "8371666c69636b3a696e7374616e63653a763101888401f68671776f726b73706163653a766563746f72736a4170702e437573746f6d01635461670ef6818300820182008263737464675072656c75646563496e74008080818263746167582401010401a2faa2a81eebe6bce6cfa94830322c77445ccc024ad3d585032abd03e9e3b2648080f6"
    );
    assert_eq!(
        hex(inst_8.hash().as_bytes()),
        "66ba6d02f80a1a875cc6357ac90b72e1a1b46bbbc16d05503b5a00afa90e64dd"
    );
}
