use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::iface::{Decl, Entity, Export, Namespace};
use crate::ir::identity::{
    AddressError, BodyHash, ByteRange, CborError, CborValue, DecodeLimits, DefId,
    ExpansionProvenance, FrameError, LimitKind, MetadataError, ModuleId, ModuleIdentity, NodePath,
    SOURCE_METADATA_DOMAIN, SOURCE_METADATA_SCHEMA, SourceHash, SourceLocation, SourceMetadata,
    SourceMetadataKey, SourcePosition, TextInputKind, TextObservation, encode_canonical,
    encode_frame,
};

fn sample_def_id(
    origin: &str,
    module: &str,
    ns: Namespace,
    name: &str,
    decl: Decl,
    app: Option<(&str, &str)>,
) -> DefId {
    let export = Export {
        entity: Entity {
            module: module.to_owned(),
            namespace: ns,
            name: name.to_owned(),
        },
        decl,
        parent: None,
        scheme: None,
        definition: None,
        blocked: None,
        at: None,
        via: Vec::new(),
    };
    let identity = match app {
        Some((pkg, site_name)) => ModuleIdentity::Application {
            template: ModuleId {
                package: origin.to_owned(),
                name: module.to_owned(),
            },
            site: ModuleId {
                package: pkg.to_owned(),
                name: site_name.to_owned(),
            },
        },
        None => ModuleIdentity::Source(ModuleId {
            package: origin.to_owned(),
            name: module.to_owned(),
        }),
    };
    let modules = BTreeMap::from([(module.to_owned(), identity)]);
    DefId::from_export(&export, &modules).expect("sample DefId")
}

fn build_sample_metadata_pair() -> (SourceMetadata, SourceMetadata) {
    let source_hash = SourceHash::from_payload(b"module Demo exposing (..)\n");
    let key = SourceMetadataKey::new("src/Demo/Mod.fl", source_hash).expect("valid key");
    let def_val = sample_def_id(
        "pkg:demo",
        "Demo.Mod",
        Namespace::Value,
        "alpha",
        Decl::Let,
        None,
    );
    let def_app = sample_def_id(
        "pkg:lib",
        "Lib.Template",
        Namespace::Type,
        "Token",
        Decl::Opaque,
        Some(("pkg:demo", "Demo.Site")),
    );
    let loc_a = SourceLocation::new(
        "src/Demo/Mod.fl",
        ByteRange::new(10, 25).expect("range"),
        Some(SourcePosition {
            line: 1,
            utf16_column: 4,
        }),
    )
    .expect("loc a");
    let loc_b = SourceLocation::new(
        "src/Demo/Mod.fl",
        ByteRange::new(30, 42).expect("range"),
        None,
    )
    .expect("loc b");
    let exp_1 = ExpansionProvenance::new(
        "meta",
        ByteRange::new(100, 140).expect("range"),
        loc_a.clone(),
        [TextInputKind::Comments, TextInputKind::RawNames],
    )
    .expect("exp 1");
    let exp_2 = ExpansionProvenance::new(
        "sql",
        ByteRange::new(145, 210).expect("range"),
        loc_b.clone(),
        [TextInputKind::SourceBytes],
    )
    .expect("exp 2");
    let obs_1 = TextObservation::observing_comments("meta", "Demo.Mod.Token", Some("Doc".into()))
        .expect("obs 1");
    let obs_2 = TextObservation::observing_source_bytes("sql", "src/Demo/Mod.fl", source_hash)
        .expect("obs 2");

    let mut meta_a = SourceMetadata::new(key.clone());
    meta_a.decl_spans = BTreeMap::from([
        (def_val.clone(), loc_a.clone()),
        (def_app.clone(), loc_b.clone()),
    ]);
    meta_a.node_spans = BTreeMap::from([
        (NodePath::root(def_val.clone()), loc_a.clone()),
        (
            NodePath::root(def_val.clone()).child(0).child(2),
            loc_b.clone(),
        ),
    ]);
    meta_a.docs = BTreeMap::from([
        (def_val.clone(), "Alpha doc".into()),
        (def_app.clone(), "Applied token doc".into()),
    ]);
    meta_a.expansions = vec![exp_1.clone(), exp_2.clone()];
    meta_a.text_observations = vec![obs_1.clone(), obs_2.clone()];

    let mut meta_b = SourceMetadata::new(key);
    meta_b.decl_spans = BTreeMap::from([
        (def_app.clone(), loc_b.clone()),
        (def_val.clone(), loc_a.clone()),
    ]);
    meta_b.node_spans = BTreeMap::from([
        (NodePath::root(def_val.clone()).child(0).child(2), loc_b),
        (NodePath::root(def_val.clone()), loc_a),
    ]);
    meta_b.docs = BTreeMap::from([
        (def_app, "Applied token doc".into()),
        (def_val, "Alpha doc".into()),
    ]);
    meta_b.expansions = vec![exp_2, exp_1.clone(), exp_1];
    meta_b.text_observations = vec![obs_2, obs_1.clone(), obs_1];
    (meta_a, meta_b)
}

#[test]
fn canonical_cbor_round_trips_and_is_independent_of_insertion_order() {
    let (meta_a, meta_b) = build_sample_metadata_pair();
    let bytes_a = meta_a.encode_canonical().expect("encode a");
    let bytes_b = meta_b.encode_canonical().expect("encode b");
    assert_eq!(bytes_a, bytes_b);

    let decoded = SourceMetadata::decode_canonical(&bytes_a, DecodeLimits::DEFAULT)
        .expect("decode canonical SourceMetadata");
    assert_eq!(decoded.encode_canonical().expect("re-encode"), bytes_a);
    assert_eq!(decoded, meta_a);
    assert_eq!(
        decoded
            .resolve_generated_offset(120)
            .expect("offset 120")
            .plugin_id,
        "meta"
    );
    assert_eq!(
        decoded
            .resolve_generated_offset(180)
            .expect("offset 180")
            .plugin_id,
        "sql"
    );
    assert!(decoded.resolve_generated_offset(50).is_none());
}

#[test]
fn rejects_invalid_paths_ranges_and_observation_fields() {
    let source_hash = SourceHash::from_payload(b"module Bad exposing (..)\n");
    for bad_path in [
        "",
        "/abs/Main.fl",
        "src/Main.fl/",
        "src//Main.fl",
        "./src/Main.fl",
        "../src/Main.fl",
        "src/../Main.fl",
        "src\\Main.fl",
        "C:Main.fl",
        "C:/src/Main.fl",
        "src/Main\0.fl",
    ] {
        assert!(
            matches!(
                SourceMetadataKey::new(bad_path, source_hash),
                Err(MetadataError::InvalidRelativePath(_))
            ),
            "expected InvalidRelativePath for `{bad_path:?}`"
        );
    }

    assert_eq!(
        SourceMetadataKey::from_checkout_path(
            Path::new("/root-a"),
            Path::new("/root-b/src/Main.fl"),
            b"module M exposing (..)\n",
        ),
        Err(MetadataError::PathOutsideRoot)
    );
    assert_eq!(
        ByteRange::new(20, 10),
        Err(MetadataError::InvalidByteRange { start: 20, end: 10 })
    );
    assert!(matches!(
        TextObservation::new("meta", "target", BTreeSet::new(), None, None),
        Err(MetadataError::InvalidStructure(_))
    ));
    assert!(matches!(
        TextObservation::observing_comments("", "target", None),
        Err(MetadataError::InvalidStructure(_))
    ));
    assert!(matches!(
        TextObservation::observing_comments("meta", "", None),
        Err(MetadataError::InvalidStructure(_))
    ));
}

fn empty_metadata_payload(source_hash: SourceHash) -> CborValue {
    CborValue::Array(vec![
        CborValue::Array(vec![
            CborValue::from("src/Main.fl"),
            CborValue::semantic_ref(source_hash),
        ]),
        CborValue::Array(vec![]),
        CborValue::Array(vec![]),
        CborValue::Array(vec![]),
        CborValue::Array(vec![]),
        CborValue::Array(vec![]),
    ])
}

#[test]
fn rejects_wrong_frames_foreign_address_domains_and_limit_violations() {
    let source_hash = SourceHash::from_payload(b"module Bad exposing (..)\n");
    let empty_payload = empty_metadata_payload(source_hash);

    let wrong_domain = encode_frame(
        "flick:source-metadata:v2",
        SOURCE_METADATA_SCHEMA,
        &empty_payload,
    )
    .expect("frame");
    assert_eq!(
        SourceMetadata::decode_canonical(&wrong_domain, DecodeLimits::DEFAULT),
        Err(MetadataError::Frame(FrameError::UnknownDomain {
            expected: SOURCE_METADATA_DOMAIN.to_owned(),
            found: "flick:source-metadata:v2".to_owned(),
        }))
    );

    let future_schema = encode_frame(SOURCE_METADATA_DOMAIN, 2, &empty_payload).expect("frame");
    assert_eq!(
        SourceMetadata::decode_canonical(&future_schema, DecodeLimits::DEFAULT),
        Err(MetadataError::Frame(FrameError::UnknownSchema {
            domain: SOURCE_METADATA_DOMAIN.to_owned(),
            found: 2,
            max_supported: SOURCE_METADATA_SCHEMA,
        }))
    );

    let mut fake_body_wire = [0_u8; 36];
    fake_body_wire[..4].copy_from_slice(&[1, 1, BodyHash::DOMAIN_TAG, 1]);
    let wrong_hash_wire = encode_frame(
        SOURCE_METADATA_DOMAIN,
        SOURCE_METADATA_SCHEMA,
        &CborValue::Array(vec![
            CborValue::Array(vec![
                CborValue::from("src/Main.fl"),
                CborValue::Bytes(fake_body_wire.to_vec()),
            ]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
            CborValue::Array(vec![]),
        ]),
    )
    .expect("frame");
    assert_eq!(
        SourceMetadata::decode_canonical(&wrong_hash_wire, DecodeLimits::DEFAULT),
        Err(MetadataError::Address(AddressError::Domain {
            expected: SourceHash::DOMAIN_TAG,
            found: BodyHash::DOMAIN_TAG,
        }))
    );

    let valid_wire = encode_frame(
        SOURCE_METADATA_DOMAIN,
        SOURCE_METADATA_SCHEMA,
        &empty_payload,
    )
    .expect("valid frame");
    let tight = DecodeLimits {
        max_bytes: 8,
        max_depth: 64,
        max_items: 1_000,
    };
    assert_eq!(
        SourceMetadata::decode_canonical(&valid_wire, tight),
        Err(MetadataError::Frame(FrameError::Cbor(
            CborError::LimitExceeded(LimitKind::Bytes {
                limit: 8,
                actual: u64::try_from(valid_wire.len()).expect("len fits u64"),
            })
        )))
    );
    assert!(!encode_canonical(&empty_payload).is_empty());
}

#[test]
fn rejects_unsorted_and_duplicate_wire_collections() {
    let source_hash = SourceHash::from_payload(b"module Bad exposing (..)\n");
    let make_obs = |plugin: &str, kinds: Vec<u8>| {
        CborValue::Array(vec![
            CborValue::from(plugin),
            CborValue::from("target"),
            CborValue::Array(kinds.into_iter().map(CborValue::from).collect()),
            CborValue::Null,
            CborValue::Null,
        ])
    };
    let with_observations = |obs: Vec<CborValue>| {
        encode_frame(
            SOURCE_METADATA_DOMAIN,
            SOURCE_METADATA_SCHEMA,
            &CborValue::Array(vec![
                CborValue::Array(vec![
                    CborValue::from("src/Main.fl"),
                    CborValue::semantic_ref(source_hash),
                ]),
                CborValue::Array(vec![]),
                CborValue::Array(vec![]),
                CborValue::Array(vec![]),
                CborValue::Array(vec![]),
                CborValue::Array(obs),
            ]),
        )
        .expect("frame")
    };

    assert_eq!(
        SourceMetadata::decode_canonical(
            &with_observations(vec![make_obs("z", vec![1]), make_obs("a", vec![1])]),
            DecodeLimits::DEFAULT,
        ),
        Err(MetadataError::NonCanonicalOrder("text_observations"))
    );
    assert_eq!(
        SourceMetadata::decode_canonical(
            &with_observations(vec![make_obs("meta", vec![1, 1])]),
            DecodeLimits::DEFAULT,
        ),
        Err(MetadataError::NonCanonicalOrder("text_observation.kinds"))
    );
}
