//! Negative validation tests ensuring `validate_sidecar` and `SemanticSidecar::decode_canonical`
//! reject dangling IDs, mixed/unknown schemas, and contradictory derived facts while legacy
//! `Program` decoding stays completely unaffected.

use std::path::Path;

use flick_ir::{Dict, Program};

use super::materialize_fixture;
use super::round_trip::RICH_MODULE;
use crate::iface::{Decl, Entity, Export, Namespace};
use crate::ir::identity::{
    ArtifactHash, BodyHash, CborValue, DecodeLimits, DefId, EvidenceHash, EvidenceMode,
    EvidenceScope, ExprRoot, FrameError, InstanceEvidenceKind, InstanceHash, InstanceId,
    InterfaceHash, ItemRef, ModuleId, ModuleIdentity, NodePath, SIDECAR_DOMAIN, SemanticSidecar,
    SidecarError, SourceLocation, TypeDeclRef, TypeHash, ValueId, canonical_dict_evidence,
    canonical_export_with_provenance, decode_canonical, encode_canonical, encode_frame,
    validate_sidecar,
};

fn rich_fixture() -> (Program, SemanticSidecar) {
    let (_, _, program, sidecar) = materialize_fixture(
        Path::new("/workspace/val"),
        "workspace:val",
        &[("src/App/Rich.fl", RICH_MODULE)],
        &["src/App/Rich.fl"],
    );
    validate_sidecar(&program, &sidecar).expect("baseline fixture must validate");
    (program, sidecar)
}

fn bogus_def(name: &str, decl: Decl) -> DefId {
    DefId::try_new(
        "workspace:val",
        Entity {
            module: "App.Rich".into(),
            namespace: Namespace::Value,
            name: name.into(),
        },
        decl,
        None,
    )
    .expect("valid DefId")
}

#[test]
fn rejects_dangling_module_item_type_and_def_references_in_contracts() {
    let (program, baseline) = rich_fixture();

    let mut bad = baseline.clone();
    bad.contracts.modules[0].module_index = 99;
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::DanglingModuleRef {
            module_index: 99,
            ..
        })
    ));

    let mut bad = baseline.clone();
    bad.contracts.modules[0]
        .declarations
        .iter_mut()
        .find(|d| d.item_ref.is_some())
        .expect("linked item_ref")
        .item_ref = Some(ItemRef {
        module_index: 0,
        item_index: 999,
    });
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::DanglingItemRef(ItemRef {
            module_index: 0,
            item_index: 999
        }))
    ));

    let mut bad = baseline.clone();
    bad.contracts.modules[0]
        .declarations
        .iter_mut()
        .find(|d| d.type_decl_ref.is_some())
        .expect("linked type_decl_ref")
        .type_decl_ref = Some(TypeDeclRef {
        module_index: 0,
        type_index: 777,
    });
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::DanglingTypeDeclRef(TypeDeclRef {
            module_index: 0,
            type_index: 777
        }))
    ));

    // Forged `Decl::Let` with `item_ref: None` absent from `Program`.
    let mut bad = baseline.clone();
    let ghost = bogus_def("ghost_fn", Decl::Let);
    let ghost_export = Export {
        entity: ghost.entity().clone(),
        decl: Decl::Let,
        parent: None,
        scheme: None,
        definition: None,
        blocked: None,
        at: None,
        via: Vec::new(),
    };
    let canonical =
        canonical_export_with_provenance(&ghost_export, &bad.provenance).expect("canonical ghost");
    let mut ghost_decl = bad.contracts.modules[0].declarations[0].clone();
    ghost_decl.def_id = ghost.clone();
    ghost_decl.item_ref = None;
    ghost_decl.type_decl_ref = None;
    ghost_decl.type_id = None;
    ghost_decl.interface_hash = canonical.hash();
    ghost_decl.type_hash = None;
    ghost_decl.type_def_hash = None;
    ghost_decl.export_bytes = canonical.bytes().to_vec();
    bad.contracts.modules[0].declarations.push(ghost_decl);
    bad.contracts.modules[0]
        .declarations
        .sort_by(|a, b| a.def_id.cmp(&b.def_id));
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::DanglingDefId(ref id)) if **id == ghost
    ));

    // Legacy consumer still materializes the untouched Program cleanly.
    let wire_program = program.to_cbor();
    assert_eq!(
        Program::from_cbor(&wire_program).expect("legacy Program decode"),
        program
    );
}

#[test]
fn rejects_dangling_node_instance_body_and_metadata_references() {
    let (program, baseline) = rich_fixture();
    let ghost = bogus_def("ghost_fn", Decl::Let);

    let mut bad = baseline.clone();
    bad.evidence.sites[0].node.steps.push(42);
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::DanglingNodeRef(_))
    ));

    let mut bad = baseline.clone();
    bad.evidence.sites[0].node.root = ExprRoot::InstanceMethod("nonexistent".into());
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::DanglingNodeRef(_))
    ));

    let mut bad = baseline.clone();
    if let Some(entry) = bad
        .evidence
        .instances
        .iter_mut()
        .find(|e| matches!(e.kind, InstanceEvidenceKind::Declared { .. }))
    {
        let mod_id = baseline
            .provenance
            .get("App.Rich")
            .expect("App.Rich provenance")
            .clone();
        entry.kind = InstanceEvidenceKind::Declared {
            instance_id: InstanceId::try_new(mod_id, "GhostClass Int").expect("valid InstanceId"),
            type_params: Vec::new(),
        };
    }
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::DanglingInstanceId(_))
    ));

    let mut bad = baseline.clone();
    let sample_loc: SourceLocation = bad.metadata.modules[0]
        .metadata
        .decl_spans
        .values()
        .next()
        .expect("sample decl span")
        .clone();
    bad.metadata.modules[0]
        .metadata
        .decl_spans
        .insert(ghost.clone(), sample_loc.clone());
    bad.metadata.modules[0].artifact_hash = bad.metadata.modules[0]
        .metadata
        .artifact_hash()
        .expect("artifact hash");
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::DanglingDefId(ref id)) if **id == ghost
    ));

    let mut bad = baseline.clone();
    let existing_owner = bad.metadata.modules[0]
        .metadata
        .node_spans
        .keys()
        .next()
        .expect("sample node_span")
        .owner
        .clone();
    let bad_path = NodePath::new(existing_owner, vec![99, 99]);
    bad.metadata.modules[0]
        .metadata
        .node_spans
        .insert(bad_path.clone(), sample_loc);
    bad.metadata.modules[0].artifact_hash = bad.metadata.modules[0]
        .metadata
        .artifact_hash()
        .expect("artifact hash");
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::DanglingNodePath(ref p)) if **p == bad_path
    ));

    let mut bad = baseline;
    bad.bodies
        .items
        .last_mut()
        .expect("body entry")
        .item_ref
        .item_index = 999;
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::DanglingItemRef(_))
    ));
}

#[test]
fn rejects_mixed_and_unknown_protocol_schema_and_ir_versions() {
    type SchemaMutator = (&'static str, fn(&mut SemanticSidecar));
    let (program, baseline) = rich_fixture();

    let mut bad = baseline.clone();
    bad.protocol = 2;
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::UnsupportedProtocol {
            expected: 1,
            found: 2
        })
    ));

    let mutators: [SchemaMutator; 5] = [
        ("sidecar", |s| s.schema = 2),
        ("contracts", |s| s.contracts.schema = 2),
        ("evidence", |s| s.evidence.schema = 2),
        ("bodies", |s| s.bodies.schema = 2),
        ("metadata", |s| s.metadata.schema = 2),
    ];
    for (section, mutate) in mutators {
        let mut bad = baseline.clone();
        mutate(&mut bad);
        assert!(
            matches!(
                validate_sidecar(&program, &bad),
                Err(SidecarError::MixedSchema {
                    section: found_section,
                    expected: 1,
                    found: 2
                }) if found_section == section
            ),
            "expected MixedSchema for `{section}`"
        );
    }

    let mut bad = baseline.clone();
    bad.ir_version = "0.99.0".into();
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::IrVersionMismatch { .. })
    ));

    let valid_bytes = baseline.encode_canonical().expect("encode baseline");
    let raw = decode_canonical(&valid_bytes, DecodeLimits::DEFAULT).expect("raw cbor");
    let CborValue::Array(mut outer) = raw else {
        panic!("expected frame array");
    };
    outer[1] = CborValue::Unsigned(2);
    let schema_v2_bytes = encode_canonical(&CborValue::Array(outer.clone()));
    assert!(matches!(
        SemanticSidecar::decode_canonical(&schema_v2_bytes, DecodeLimits::DEFAULT),
        Err(SidecarError::Frame(FrameError::UnknownSchema {
            found: 2,
            max_supported: 1,
            ..
        }))
    ));

    outer[1] = CborValue::Unsigned(1);
    outer[0] = CborValue::from("flick:sidecar:v2");
    let wrong_domain_bytes = encode_canonical(&CborValue::Array(outer.clone()));
    assert!(matches!(
        SemanticSidecar::decode_canonical(&wrong_domain_bytes, DecodeLimits::DEFAULT),
        Err(SidecarError::Frame(FrameError::UnknownDomain { .. }))
    ));

    let CborValue::Array(mut mixed_payload) = outer[2].clone() else {
        panic!("expected payload array");
    };
    if let CborValue::Array(ref mut ev_arr) = mixed_payload[4] {
        ev_arr[0] = CborValue::Unsigned(2);
    }
    let mixed_wire = encode_frame(SIDECAR_DOMAIN, 1, &CborValue::Array(mixed_payload))
        .expect("encode mixed payload");
    assert!(matches!(
        SemanticSidecar::decode_canonical(&mixed_wire, DecodeLimits::DEFAULT),
        Err(SidecarError::MixedSchema {
            section: "evidence",
            expected: 1,
            found: 2
        })
    ));

    let mut bad = baseline;
    let export_raw = decode_canonical(
        &bad.contracts.modules[0].declarations[0].export_bytes,
        DecodeLimits::DEFAULT,
    )
    .expect("decode export bytes");
    let CborValue::Array(mut exp_frame) = export_raw else {
        panic!("expected export frame");
    };
    exp_frame[1] = CborValue::Unsigned(2);
    let bumped = encode_canonical(&CborValue::Array(exp_frame));
    bad.contracts.modules[0].declarations[0].interface_hash = InterfaceHash::from_payload(&bumped);
    bad.contracts.modules[0].declarations[0].export_bytes = bumped;
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::Frame(FrameError::UnknownSchema {
            found: 2,
            ..
        }))
    ));
}

#[test]
fn rejects_contradictory_body_and_contract_derived_hashes() {
    let (program, baseline) = rich_fixture();

    let mut bad = baseline.clone();
    let mut wire = [7_u8; 36];
    wire[..4].copy_from_slice(&[1, 1, BodyHash::DOMAIN_TAG, 1]);
    bad.bodies.items[0].body_hash = BodyHash::from_wire(&wire).expect("valid fake BodyHash");
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::ContradictoryFact {
            kind: "body_hash",
            ..
        })
    ));

    let mut bad = baseline.clone();
    bad.bodies.items[0].references.push(ValueId {
        origin: "workspace:val".into(),
        module: "App.Rich".into(),
        name: "zzzz_fake".into(),
    });
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::ContradictoryFact {
            kind: "body_references",
            ..
        })
    ));

    let mut bad = baseline.clone();
    bad.contracts.modules[0].declarations[0].interface_hash = InterfaceHash::from_payload(b"fake");
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::ContradictoryFact {
            kind: "declaration_interface_hash",
            ..
        })
    ));

    let mut bad = baseline.clone();
    bad.contracts.modules[0]
        .declarations
        .iter_mut()
        .find(|d| d.type_hash.is_some())
        .expect("typed declaration")
        .type_hash = Some(TypeHash::from_payload(b"fake-type"));
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::ContradictoryFact {
            kind: "type_hash",
            ..
        })
    ));

    let mut bad = baseline;
    bad.contracts.modules[0].exposed_interface_hash = InterfaceHash::from_payload(b"fake-mod");
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::ContradictoryFact {
            kind: "exposed_interface_hash",
            ..
        })
    ));
}

#[test]
fn rejects_contradictory_evidence_instance_metadata_and_ordering_facts() {
    let (program, baseline) = rich_fixture();

    let mut bad = baseline.clone();
    bad.evidence.sites[0].evidence_hash = EvidenceHash::from_payload(b"fake-ev");
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::ContradictoryFact {
            kind: "evidence_hash",
            ..
        })
    ));

    let mut bad = baseline.clone();
    let alt_ev = canonical_dict_evidence(
        &Dict::Site {
            place: "fake:1".into(),
            definition: "App.Rich.fake".into(),
        },
        &EvidenceScope::new(),
        &bad.provenance,
    )
    .expect("valid alt evidence");
    bad.evidence.sites[0].evidence_hash = alt_ev.hash();
    bad.evidence.sites[0].mode = alt_ev.mode();
    bad.evidence.sites[0].evidence_bytes = alt_ev.bytes().to_vec();
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::ContradictoryFact {
            kind: "evidence_hash",
            ..
        })
    ));

    let mut bad = baseline.clone();
    bad.evidence.instances[0].instance_hash = InstanceHash::from_payload(b"fake-inst");
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::ContradictoryFact {
            kind: "instance_hash",
            ..
        })
    ));

    let mut bad = baseline.clone();
    let dyn_site = bad
        .evidence
        .sites
        .iter_mut()
        .find(|s| s.mode == EvidenceMode::Dynamic)
        .expect("dynamic site");
    dyn_site.instance_hash = Some(InstanceHash::from_payload(b"illegal-on-dynamic"));
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::ContradictoryFact {
            kind: "instance_hash",
            ..
        })
    ));

    let mut bad = baseline.clone();
    bad.metadata.modules[0].artifact_hash = ArtifactHash::from_payload(b"fake-meta");
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::ContradictoryFact {
            kind: "metadata_artifact_hash",
            ..
        })
    ));

    let mut bad = baseline.clone();
    bad.provenance.insert(
        "App.WrongKey".into(),
        ModuleIdentity::Source(ModuleId::try_new("workspace:val", "App.Other").expect("valid id")),
    );
    assert!(matches!(
        validate_sidecar(&program, &bad),
        Err(SidecarError::ContradictoryFact {
            kind: "provenance",
            ..
        })
    ));

    let mut bad = baseline;
    bad.bodies.items.reverse();
    assert!(matches!(
        bad.encode_canonical(),
        Err(SidecarError::NonCanonicalOrder("bodies.items"))
    ));
}
