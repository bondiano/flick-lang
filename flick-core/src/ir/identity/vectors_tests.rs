//! Cross-platform golden semantic hash vector verification, compatibility boundary matrix,
//! and shuffle/invariance tests covering all Track 6 axes (`tests/semantic-identity/corpus-v1-*.json`).

mod bodies_and_types;
mod evidence_and_groups;
mod nominal_and_shuffle;
mod primitives_and_compat;

use std::collections::{BTreeMap, BTreeSet};

use serde::Deserialize;

use super::vectors::{hex, unhex};
use super::{DecodeLimits, decode_canonical, encode_canonical};

pub(super) struct CorpusV1 {
    pub(super) vectors: Vec<CorpusVector>,
    pub(super) distinct_pairs: Vec<DistinctPair>,
    pub(super) compatibility_boundaries: CompatibilityBoundaries,
}

#[derive(Deserialize)]
pub(super) struct AlgorithmSpec {
    pub(super) tag: u8,
    pub(super) name: String,
}

#[derive(Deserialize)]
pub(super) struct CorpusVector {
    pub(super) id: String,
    pub(super) axis: String,
    pub(super) domain: Option<String>,
    pub(super) domain_tag: Option<u8>,
    pub(super) schema: Option<u8>,
    pub(super) hash_mode: String,
    pub(super) payload_hex: Option<String>,
    pub(super) cbor_hex: String,
    pub(super) cbor_digest_hex: Option<String>,
    pub(super) digest_hex: String,
    pub(super) wire_hex: Option<String>,
    pub(super) type_hash_digest_hex: Option<String>,
    pub(super) type_hash_wire_hex: Option<String>,
    pub(super) query_name: Option<String>,
    pub(super) query_key_digest_hex: Option<String>,
    pub(super) query_key_wire_hex: Option<String>,
}

#[derive(Deserialize)]
pub(super) struct DistinctPair {
    pub(super) left: String,
    pub(super) right: String,
    pub(super) reason: String,
}

#[derive(Deserialize)]
pub(super) struct CompatibilityBoundaries {
    pub(super) wire_address_cases: Vec<WireCompatCase>,
    pub(super) frame_cases: Vec<FrameCompatCase>,
}

#[derive(Deserialize)]
pub(super) struct WireCompatCase {
    pub(super) name: String,
    pub(super) expected_domain: Option<u8>,
    pub(super) found_domain: Option<u8>,
    pub(super) wire_hex: String,
    pub(super) expected_status: String,
    pub(super) expected_value: Option<usize>,
}

#[derive(Deserialize)]
pub(super) struct FrameCompatCase {
    pub(super) name: String,
    pub(super) expected_domain: String,
    pub(super) max_supported_schema: u8,
    pub(super) hex: String,
    pub(super) expected_status: String,
}

#[derive(Deserialize)]
struct CorpusSliceFile {
    corpus_version: String,
    protocol: u8,
    algorithm: AlgorithmSpec,
    axis: String,
    vectors: Vec<CorpusVector>,
}

#[derive(Deserialize)]
struct CorpusCompatFile {
    corpus_version: String,
    protocol: u8,
    algorithm: AlgorithmSpec,
    distinct_pairs: Vec<DistinctPair>,
    compatibility_boundaries: CompatibilityBoundaries,
}

fn assert_corpus_header(label: &str, version: &str, protocol: u8, algorithm: &AlgorithmSpec) {
    assert_eq!(
        version, "flick:semantic-identity-corpus:v1",
        "{label}: corpus_version"
    );
    assert_eq!(protocol, 1, "{label}: protocol");
    assert_eq!(algorithm.tag, 1, "{label}: algorithm.tag");
    assert_eq!(algorithm.name, "blake3-256", "{label}: algorithm.name");
}

pub(super) fn load_corpus() -> CorpusV1 {
    let slices: [(&str, &str); 9] = [
        (
            "corpus-v1-primitives.json",
            include_str!("../../../../tests/semantic-identity/corpus-v1-primitives.json"),
        ),
        (
            "corpus-v1-bodies.json",
            include_str!("../../../../tests/semantic-identity/corpus-v1-bodies.json"),
        ),
        (
            "corpus-v1-types-records.json",
            include_str!("../../../../tests/semantic-identity/corpus-v1-types-records.json"),
        ),
        (
            "corpus-v1-types-rows.json",
            include_str!("../../../../tests/semantic-identity/corpus-v1-types-rows.json"),
        ),
        (
            "corpus-v1-nominal.json",
            include_str!("../../../../tests/semantic-identity/corpus-v1-nominal.json"),
        ),
        (
            "corpus-v1-evidence.json",
            include_str!("../../../../tests/semantic-identity/corpus-v1-evidence.json"),
        ),
        (
            "corpus-v1-groups.json",
            include_str!("../../../../tests/semantic-identity/corpus-v1-groups.json"),
        ),
        (
            "corpus-v1-manifests.json",
            include_str!("../../../../tests/semantic-identity/corpus-v1-manifests.json"),
        ),
        (
            "corpus-v1-packages.json",
            include_str!("../../../../tests/semantic-identity/corpus-v1-packages.json"),
        ),
    ];

    let mut vectors = Vec::new();
    for (name, raw) in slices {
        let slice: CorpusSliceFile =
            serde_json::from_str(raw).unwrap_or_else(|err| panic!("invalid {name}: {err}"));
        assert_corpus_header(
            name,
            &slice.corpus_version,
            slice.protocol,
            &slice.algorithm,
        );
        for vec in &slice.vectors {
            assert_eq!(vec.axis, slice.axis, "{name}: vector `{}` axis", vec.id);
        }
        vectors.extend(slice.vectors);
    }

    let compat: CorpusCompatFile = serde_json::from_str(include_str!(
        "../../../../tests/semantic-identity/corpus-v1-compat.json"
    ))
    .expect("valid corpus-v1-compat.json");
    assert_corpus_header(
        "corpus-v1-compat.json",
        &compat.corpus_version,
        compat.protocol,
        &compat.algorithm,
    );

    CorpusV1 {
        vectors,
        distinct_pairs: compat.distinct_pairs,
        compatibility_boundaries: compat.compatibility_boundaries,
    }
}

pub(super) fn vectors_by_id(corpus: &CorpusV1) -> BTreeMap<&str, &CorpusVector> {
    let mut map = BTreeMap::new();
    for vec in &corpus.vectors {
        let prev = map.insert(vec.id.as_str(), vec);
        assert!(prev.is_none(), "duplicate corpus vector id `{}`", vec.id);
    }
    map
}

pub(super) fn assert_cbor_round_trip(bytes: &[u8], label: &str) {
    let decoded = decode_canonical(bytes, DecodeLimits::DEFAULT)
        .unwrap_or_else(|err| panic!("{label}: failed strict D04 CBOR decode: {err}"));
    assert_eq!(
        encode_canonical(&decoded),
        bytes,
        "{label}: canonical CBOR must round-trip byte-for-byte"
    );
}

pub(super) fn assert_vector_match(
    vec: &CorpusVector,
    actual_cbor: &[u8],
    actual_digest: &[u8; 32],
    actual_wire: Option<[u8; 36]>,
) {
    assert_cbor_round_trip(actual_cbor, &vec.id);
    assert_eq!(
        hex(actual_cbor),
        vec.cbor_hex,
        "{}: canonical CBOR hex mismatch",
        vec.id
    );
    assert_eq!(
        hex(actual_digest),
        vec.digest_hex,
        "{}: BLAKE3-256 digest mismatch",
        vec.id
    );
    if let Some(expected_cbor_digest) = vec.cbor_digest_hex.as_deref() {
        assert_eq!(
            blake3::hash(actual_cbor).to_hex().as_str(),
            expected_cbor_digest,
            "{}: raw CBOR BLAKE3 digest mismatch",
            vec.id
        );
    }
    match (actual_wire, vec.wire_hex.as_deref()) {
        (Some(wire), Some(expected_wire)) => {
            assert_eq!(
                hex(&wire),
                expected_wire,
                "{}: 36-byte wire address mismatch",
                vec.id
            );
            assert_eq!(wire[0], 1, "{}: protocol byte must be 1", vec.id);
            assert_eq!(wire[1], 1, "{}: algorithm byte must be 1", vec.id);
            if let Some(tag) = vec.domain_tag {
                assert_eq!(wire[2], tag, "{}: domain tag byte mismatch", vec.id);
            }
            if let Some(schema) = vec.schema {
                assert_eq!(wire[3], schema, "{}: schema byte mismatch", vec.id);
            }
            assert_eq!(&wire[4..], actual_digest, "{}: wire digest slice", vec.id);
        }
        (None, None) => {}
        (actual, expected) => panic!(
            "{}: wire_hex presence mismatch (actual={}, expected={})",
            vec.id,
            actual.is_some(),
            expected.is_some()
        ),
    }
}

#[test]
fn corpus_manifest_covers_every_axis_round_trips_and_enforces_all_inequalities() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);

    let axes: BTreeSet<&str> = corpus.vectors.iter().map(|v| v.axis.as_str()).collect();
    for required in [
        "cbor_primitives",
        "local_bodies",
        "type_schemes",
        "nominal_and_applications",
        "dictionary_evidence",
        "recursive_groups",
    ] {
        assert!(
            axes.contains(required),
            "corpus missing required Track 6 axis `{required}`"
        );
    }

    for vec in &corpus.vectors {
        let bytes = unhex(&vec.cbor_hex);
        assert_cbor_round_trip(&bytes, &vec.id);
        if vec.hash_mode == "raw" || vec.hash_mode == "frame" {
            assert_eq!(
                blake3::hash(&bytes).to_hex().as_str(),
                vec.digest_hex,
                "{}: BLAKE3 digest of canonical CBOR",
                vec.id
            );
        }
        if let Some(expected_domain) = vec.domain.as_deref()
            && vec.hash_mode != "payload_bytes"
        {
            let expected_schema = vec.schema.expect("framed vector has schema");
            let frame = super::decode_frame(
                &bytes,
                expected_domain,
                expected_schema,
                DecodeLimits::DEFAULT,
            )
            .unwrap_or_else(|err| panic!("{}: decode_frame failed: {err}", vec.id));
            assert_eq!(frame.schema, expected_schema);
        }
    }

    assert!(!corpus.distinct_pairs.is_empty());
    for pair in &corpus.distinct_pairs {
        let left = by_id
            .get(pair.left.as_str())
            .unwrap_or_else(|| panic!("unknown left vector `{}`", pair.left));
        let right = by_id
            .get(pair.right.as_str())
            .unwrap_or_else(|| panic!("unknown right vector `{}`", pair.right));
        assert_ne!(
            left.digest_hex, right.digest_hex,
            "inequality `{}` vs `{}` ({}) collided",
            pair.left, pair.right, pair.reason
        );
        assert_ne!(
            left.cbor_hex, right.cbor_hex,
            "inequality `{}` vs `{}` ({}) had identical CBOR",
            pair.left, pair.right, pair.reason
        );
    }
}
