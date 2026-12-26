//! Golden CBOR primitive vectors and full compatibility/version-axis boundary matrix.

use std::collections::BTreeMap;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

use flick_ir::Program;

use super::{assert_vector_match, load_corpus, vectors_by_id};
use crate::diagnostics::Severity;
use crate::implicit_packages::IMPLICIT_PACKAGES;
use crate::ir::identity::vectors::{hex, unhex};
use crate::ir::identity::{
    ActionKey, AddressError, ArtifactHash, BodyHash, CANONICAL_F32_NAN_BITS,
    CANONICAL_F64_NAN_BITS, CborError, CborValue, CodeHash, DecodeLimits, EvidenceHash, FactHash,
    FrameError, InstanceHash, InterfaceHash, LayoutHash, ManifestHash, PackageOrigins, ProofHash,
    QueryKey, SIDECAR_DOMAIN, SemanticRef, SemanticSidecar, SidecarError, SourceHash,
    SpecializationKey, TypeHash, decode_canonical, decode_frame, encode_canonical, encode_frame,
    validate_sidecar,
};
use crate::project::config::{Build, Config, Kind, TestConfig};
use crate::project::{Host, Project, SidecarOptions, compile};
use crate::source::SourceMap;
use crate::types::Thresholds;

#[test]
fn golden_domain_addresses_match_corpus() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);
    let sample = &[0x00_u8, 0xff, 0x42];

    let addr_cases: [(&str, [u8; 32], [u8; 36]); 4] = [
        (
            "addr.type_sample",
            *TypeHash::from_payload(sample).as_bytes(),
            TypeHash::from_payload(sample).to_wire(),
        ),
        (
            "addr.interface_sample",
            *InterfaceHash::from_payload(sample).as_bytes(),
            InterfaceHash::from_payload(sample).to_wire(),
        ),
        (
            "addr.action_sample",
            *ActionKey::from_payload(sample).as_bytes(),
            ActionKey::from_payload(sample).to_wire(),
        ),
        (
            "addr.artifact_sample",
            *ArtifactHash::from_payload(sample).as_bytes(),
            ArtifactHash::from_payload(sample).to_wire(),
        ),
    ];
    for (id, digest, wire) in addr_cases {
        let vec = by_id[id];
        assert_eq!(vec.payload_hex.as_deref(), Some("00ff42"));
        let preimage = encode_frame(
            vec.domain.as_deref().expect("domain"),
            vec.schema.expect("schema"),
            &CborValue::Bytes(sample.to_vec()),
        )
        .expect("encode bytes frame");
        assert_vector_match(vec, &preimage, &digest, Some(wire));
    }
}

#[test]
fn golden_cbor_primitives_match_corpus() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);
    let type_addr = TypeHash::from_payload(&[0x00, 0xff, 0x42]);
    let rfc_map = CborValue::try_map([
        (CborValue::Bool(false), CborValue::from(8_u32)),
        (
            CborValue::Array(vec![CborValue::from(-1_i32)]),
            CborValue::from(7_u32),
        ),
        (CborValue::from("aa"), CborValue::from(5_u32)),
        (CborValue::from(100_u32), CborValue::from(2_u32)),
        (CborValue::from(10_u32), CborValue::from(1_u32)),
        (CborValue::from(-1_i32), CborValue::from(3_u32)),
        (CborValue::from("z"), CborValue::from(4_u32)),
        (
            CborValue::Array(vec![CborValue::from(100_u32)]),
            CborValue::from(6_u32),
        ),
    ])
    .expect("RFC 8949 map");

    let primitives: [(&str, CborValue); 18] = [
        ("cbor.uint_0", CborValue::Unsigned(0)),
        ("cbor.uint_23", CborValue::Unsigned(23)),
        ("cbor.uint_24", CborValue::Unsigned(24)),
        ("cbor.u64_max", CborValue::Unsigned(u64::MAX)),
        ("cbor.i64_min", CborValue::from_i64(i64::MIN)),
        ("cbor.neg_min", CborValue::Negative(u64::MAX)),
        ("cbor.bigint_0", CborValue::bigint_from_i128(0)),
        (
            "cbor.bigint_pos_2_128",
            CborValue::bigint_from_decimal("340282366920938463463374607431768211456")
                .expect("+2^128"),
        ),
        (
            "cbor.bigint_neg_2_128",
            CborValue::bigint_from_decimal("-340282366920938463463374607431768211456")
                .expect("-2^128"),
        ),
        ("cbor.f64_pos_zero", CborValue::float64(0.0_f64)),
        ("cbor.f64_neg_zero", CborValue::float64(-0.0_f64)),
        (
            "cbor.f64_qnan",
            CborValue::float64(f64::from_bits(CANONICAL_F64_NAN_BITS)),
        ),
        ("cbor.f32_pos_zero", CborValue::float32(0.0_f32)),
        ("cbor.f32_neg_zero", CborValue::float32(-0.0_f32)),
        (
            "cbor.f32_qnan",
            CborValue::float32(f32::from_bits(CANONICAL_F32_NAN_BITS)),
        ),
        ("cbor.ref_type_wire", CborValue::semantic_ref(type_addr)),
        (
            "cbor.ref_type_tuple",
            CborValue::semantic_ref_tuple(type_addr),
        ),
        ("cbor.map_rfc8949", rfc_map),
    ];

    let total_primitives = corpus
        .vectors
        .iter()
        .filter(|v| v.axis == "cbor_primitives")
        .count();
    assert_eq!(total_primitives, 4 + primitives.len());

    for (id, value) in &primitives {
        let vec = by_id[id];
        let encoded = encode_canonical(value);
        let digest = *blake3::hash(&encoded).as_bytes();
        assert_vector_match(vec, &encoded, &digest, None);
    }

    assert_eq!(
        hex(&encode_canonical(&CborValue::float64(f64::from_bits(
            0xfff8_cafe_babe_0001
        )))),
        by_id["cbor.f64_qnan"].cbor_hex
    );
    assert_eq!(
        hex(&encode_canonical(&CborValue::float32(f32::from_bits(
            0xffc0_beef
        )))),
        by_id["cbor.f32_qnan"].cbor_hex
    );
}

fn decode_typed_wire(domain_tag: u8, wire: &[u8]) -> Result<[u8; 36], AddressError> {
    match domain_tag {
        1 => SourceHash::from_wire(wire).map(SourceHash::to_wire),
        2 => TypeHash::from_wire(wire).map(TypeHash::to_wire),
        3 => InterfaceHash::from_wire(wire).map(InterfaceHash::to_wire),
        4 => BodyHash::from_wire(wire).map(BodyHash::to_wire),
        5 => CodeHash::from_wire(wire).map(CodeHash::to_wire),
        6 => InstanceHash::from_wire(wire).map(InstanceHash::to_wire),
        7 => EvidenceHash::from_wire(wire).map(EvidenceHash::to_wire),
        8 => FactHash::from_wire(wire).map(FactHash::to_wire),
        9 => ProofHash::from_wire(wire).map(ProofHash::to_wire),
        10 => LayoutHash::from_wire(wire).map(LayoutHash::to_wire),
        11 => SpecializationKey::from_wire(wire).map(SpecializationKey::to_wire),
        12 => QueryKey::from_wire(wire).map(QueryKey::to_wire),
        13 => ActionKey::from_wire(wire).map(ActionKey::to_wire),
        14 => ArtifactHash::from_wire(wire).map(ArtifactHash::to_wire),
        15 => ManifestHash::from_wire(wire).map(ManifestHash::to_wire),
        other => Err(AddressError::UnknownDomain(other)),
    }
}

#[test]
fn compatibility_matrix_pins_wire_address_boundaries() {
    let corpus = load_corpus();
    let cases = &corpus.compatibility_boundaries.wire_address_cases;
    assert!(!cases.is_empty());

    for case in cases {
        let wire = unhex(&case.wire_hex);
        let result = match case.expected_domain {
            Some(tag) => decode_typed_wire(tag, &wire),
            None => SemanticRef::from_wire(&wire).map(SemanticRef::to_wire),
        };
        match case.expected_status.as_str() {
            "ok" => {
                let decoded =
                    result.unwrap_or_else(|err| panic!("`{}` must accept: {err}", case.name));
                assert_eq!(decoded.as_slice(), wire.as_slice(), "{}", case.name);
                let generic = SemanticRef::from_wire(&wire)
                    .unwrap_or_else(|err| panic!("`{}` SemanticRef::from_wire: {err}", case.name));
                assert_eq!(generic.to_wire().as_slice(), wire.as_slice());
            }
            "protocol" => {
                let want = u8::try_from(case.expected_value.expect("protocol value"))
                    .expect("protocol fits u8");
                assert_eq!(result, Err(AddressError::Protocol(want)), "{}", case.name);
                assert_eq!(
                    SemanticRef::from_wire(&wire),
                    Err(AddressError::Protocol(want)),
                    "{}",
                    case.name
                );
            }
            "algorithm" => {
                let want = u8::try_from(case.expected_value.expect("algorithm value"))
                    .expect("algorithm fits u8");
                assert_eq!(result, Err(AddressError::Algorithm(want)), "{}", case.name);
                assert_eq!(
                    SemanticRef::from_wire(&wire),
                    Err(AddressError::Algorithm(want)),
                    "{}",
                    case.name
                );
            }
            "unknown_domain" => {
                let want = u8::try_from(case.expected_value.expect("domain value"))
                    .expect("domain fits u8");
                assert_eq!(
                    result,
                    Err(AddressError::UnknownDomain(want)),
                    "{}",
                    case.name
                );
            }
            "domain_mismatch" => {
                let expected = case.expected_domain.expect("expected_domain");
                let found = case.found_domain.expect("found_domain");
                assert_eq!(
                    result,
                    Err(AddressError::Domain { expected, found }),
                    "{}",
                    case.name
                );
            }
            "schema" => {
                let want = u8::try_from(case.expected_value.expect("schema value"))
                    .expect("schema fits u8");
                assert_eq!(result, Err(AddressError::Schema(want)), "{}", case.name);
                assert_eq!(
                    SemanticRef::from_wire(&wire),
                    Err(AddressError::Schema(want)),
                    "{}",
                    case.name
                );
            }
            "length" => {
                let want = case.expected_value.expect("length value");
                assert_eq!(result, Err(AddressError::Length(want)), "{}", case.name);
            }
            other => panic!("unexpected wire compatibility status `{other}`"),
        }
    }
}

#[test]
fn compatibility_matrix_pins_cbor_frame_boundaries() {
    let corpus = load_corpus();
    let cases = &corpus.compatibility_boundaries.frame_cases;
    assert!(!cases.is_empty());

    for case in cases {
        let bytes = unhex(&case.hex);
        let res = decode_frame(
            &bytes,
            &case.expected_domain,
            case.max_supported_schema,
            DecodeLimits::DEFAULT,
        );
        match case.expected_status.as_str() {
            "ok" => {
                let frame = res.unwrap_or_else(|err| panic!("`{}` must accept: {err}", case.name));
                assert_eq!(frame.domain, case.expected_domain, "{}", case.name);
                assert_eq!(
                    encode_frame(&frame.domain, frame.schema, &frame.payload).expect("re-encode"),
                    bytes,
                    "{}",
                    case.name
                );
            }
            "unknown_domain" => assert!(
                matches!(res, Err(FrameError::UnknownDomain { .. })),
                "`{}` expected UnknownDomain, got {res:?}",
                case.name
            ),
            "unknown_schema" => assert!(
                matches!(res, Err(FrameError::UnknownSchema { .. })),
                "`{}` expected UnknownSchema, got {res:?}",
                case.name
            ),
            "invalid_structure" => assert_eq!(
                res,
                Err(FrameError::InvalidStructure),
                "`{}` expected InvalidStructure",
                case.name
            ),
            "trailing_bytes" => assert!(
                matches!(res, Err(FrameError::Cbor(CborError::TrailingBytes { .. }))),
                "`{}` expected TrailingBytes, got {res:?}",
                case.name
            ),
            "non_canonical_head" => assert!(
                matches!(
                    res,
                    Err(FrameError::Cbor(CborError::NonCanonicalHead { .. }))
                ),
                "`{}` expected NonCanonicalHead, got {res:?}",
                case.name
            ),
            other => panic!("unexpected frame compatibility status `{other}`"),
        }
    }
}

struct SingleFileHost {
    path: PathBuf,
    source: String,
}

impl Host for SingleFileHost {
    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        if path == self.path {
            Ok(self.source.as_bytes().to_vec())
        } else {
            Err(ErrorKind::NotFound.into())
        }
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

fn build_compat_sidecar() -> (Program, SemanticSidecar) {
    let root = Path::new("/workspace/compat-sidecar");
    let file_path = root.join("src/App.fl");
    let host = SingleFileHost {
        path: file_path.clone(),
        source: "module App exposing (answer)\nanswer : Int\nlet answer = 7\n".into(),
    };
    let mut sources = SourceMap::default();
    let project = Project {
        root: root.to_path_buf(),
        config_file: sources.add(root.join("flick.toml").display().to_string(), ""),
        workspace: None,
        config: Config {
            kind: Kind::Lib,
            source_dir: "src".into(),
            test_dir: "test".into(),
            proof_dir: "proofs".into(),
            entries: Vec::new(),
            dependencies: Vec::new(),
            target_dependencies: Vec::new(),
            package: None,
            host: None,
            build: Build::default(),
            targets: BTreeMap::new(),
            memory: BTreeMap::new(),
            sql_dialect: Default::default(),
            allow: Vec::new(),
            max_params_by_function: Vec::new(),
            std_prelude: true,
            no_let_assert: false,
            unused_proof_premises: false,
            thresholds: Thresholds::default(),
            plugins: BTreeMap::new(),
            tools: BTreeMap::new(),
            test: TestConfig::default(),
        },
    };
    let (diags, compilation) = compile(&host, &mut sources, Some(&project), &[file_path]);
    assert!(diags.iter().all(|d| d.severity != Severity::Error));
    let origins = PackageOrigins::new("workspace:compat")
        .expect("origin")
        .with_builtins();
    let (program, sidecar) = compilation
        .materialize_program_with_sidecar(
            "flick test",
            &sources,
            &origins,
            &SidecarOptions::new().with_checkout_root(root),
        )
        .expect("materialize sidecar");
    validate_sidecar(&program, &sidecar).expect("baseline validates");
    (program, sidecar)
}

#[test]
fn sidecar_version_axis_matrix_rejects_protocol_domain_schema_and_ir_drift() {
    let (program, sidecar) = build_compat_sidecar();
    let wire = sidecar.encode_canonical().expect("encode sidecar");
    let CborValue::Array(outer) =
        decode_canonical(&wire, DecodeLimits::DEFAULT).expect("decode raw sidecar")
    else {
        panic!("expected frame array");
    };

    let mut wrong_domain = outer.clone();
    wrong_domain[0] = CborValue::from("flick:sidecar:v2");
    assert!(matches!(
        SemanticSidecar::decode_canonical(
            &encode_canonical(&CborValue::Array(wrong_domain)),
            DecodeLimits::DEFAULT
        ),
        Err(SidecarError::Frame(FrameError::UnknownDomain { .. }))
    ));

    let mut future_schema = outer.clone();
    future_schema[1] = CborValue::Unsigned(2);
    assert!(matches!(
        SemanticSidecar::decode_canonical(
            &encode_canonical(&CborValue::Array(future_schema)),
            DecodeLimits::DEFAULT
        ),
        Err(SidecarError::Frame(FrameError::UnknownSchema {
            found: 2,
            max_supported: 1,
            ..
        }))
    ));

    let mut bad_proto = sidecar.clone();
    bad_proto.protocol = 2;
    assert!(matches!(
        validate_sidecar(&program, &bad_proto),
        Err(SidecarError::UnsupportedProtocol {
            expected: 1,
            found: 2
        })
    ));

    let CborValue::Array(mut payload) = outer[2].clone() else {
        panic!("expected payload array");
    };
    if let CborValue::Array(ref mut contracts_arr) = payload[3] {
        contracts_arr[0] = CborValue::Unsigned(2);
    }
    let mixed = encode_frame(SIDECAR_DOMAIN, 1, &CborValue::Array(payload)).expect("mixed frame");
    assert!(matches!(
        SemanticSidecar::decode_canonical(&mixed, DecodeLimits::DEFAULT),
        Err(SidecarError::MixedSchema {
            section: "contracts",
            expected: 1,
            found: 2
        })
    ));

    let mut bad_ir = sidecar;
    bad_ir.ir_version = "99.0.0".into();
    assert!(matches!(
        validate_sidecar(&program, &bad_ir),
        Err(SidecarError::IrVersionMismatch { .. })
    ));
}
