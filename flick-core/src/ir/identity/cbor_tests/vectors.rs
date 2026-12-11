use std::collections::BTreeMap;

use flick_ir::Lit;

use super::{D04Vectors, blake3_hex, hex, literal_item, unhex};
use crate::ir::identity::{
    ActionKey, AddressError, BodyHash, CANONICAL_F32_NAN_BITS, CANONICAL_F64_NAN_BITS,
    CanonicalKey, CborError, CborValue, CodeHash, DecodeLimits, Sign, TypeHash, canonical_body,
    decode_canonical, decode_frame, encode_canonical, encode_frame,
};
use crate::ir::tests::lower_text;

#[test]
fn pinned_d04_positive_vectors_match_bytes_and_blake3() {
    let fixture: D04Vectors = serde_json::from_str(include_str!(
        "../../../../../tests/semantic-identity/cbor-d04-v1.json"
    ))
    .expect("d04 vectors fixture");
    assert_eq!(fixture.profile, "flick:cbor-d04:v1");

    let type_addr = TypeHash::from_payload(&[0x00, 0xff, 0x42]);
    let pos_2_128 =
        CborValue::bigint_from_decimal("340282366920938463463374607431768211456").expect("2^128");
    let neg_2_128 =
        CborValue::bigint_from_decimal("-340282366920938463463374607431768211456").expect("-2^128");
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
    .expect("RFC 8949 §4.2.1 example map");

    let by_name: BTreeMap<&str, CborValue> = BTreeMap::from([
        ("u64_max", CborValue::from_u64(u64::MAX)),
        ("i64_min", CborValue::from_i64(i64::MIN)),
        ("cbor_neg_min", CborValue::Negative(u64::MAX)),
        ("bigint_zero", CborValue::bigint_from_i128(0)),
        ("bigint_pos_2_128", pos_2_128),
        ("bigint_neg_2_128", neg_2_128),
        (
            "bigint_256",
            CborValue::bigint(Sign::NonNegative, &[0, 0, 1, 0]),
        ),
        ("f64_pos_zero", CborValue::float64(0.0_f64)),
        ("f64_neg_zero", CborValue::float64(-0.0_f64)),
        ("f64_canonical_nan", CborValue::float64(f64::NAN)),
        ("f32_pos_zero", CborValue::float32(0.0_f32)),
        ("f32_neg_zero", CborValue::float32(-0.0_f32)),
        ("f32_canonical_nan", CborValue::float32(f32::NAN)),
        ("ref_type_wire_36b", CborValue::semantic_ref(type_addr)),
        ("ref_type_tuple", CborValue::semantic_ref_tuple(type_addr)),
        ("rfc8949_map_order", rfc_map),
    ]);

    assert_eq!(fixture.positive.len(), by_name.len());
    for vector in &fixture.positive {
        let value = by_name.get(vector.name.as_str()).unwrap_or_else(|| {
            panic!("missing test builder for positive vector `{}`", vector.name)
        });
        let encoded = encode_canonical(value);
        assert_eq!(
            hex(&encoded),
            vector.hex,
            "hex mismatch for `{}`",
            vector.name
        );
        assert_eq!(
            blake3_hex(&encoded),
            vector.blake3,
            "BLAKE3 mismatch for `{}`",
            vector.name
        );
        let decoded = decode_canonical(&encoded, DecodeLimits::DEFAULT)
            .unwrap_or_else(|err| panic!("decode failed for `{}`: {err}", vector.name));
        assert_eq!(&decoded, value, "round-trip mismatch for `{}`", vector.name);
        assert_eq!(encode_canonical(&decoded), encoded);
    }
}

#[test]
fn bigint_canonicalization_and_rejection_rules() {
    let zero_bytes = unhex("830df440");
    for candidate in [
        CborValue::bigint(Sign::NonNegative, &[]),
        CborValue::bigint(Sign::Negative, &[]),
        CborValue::bigint(Sign::NonNegative, &[0, 0, 0]),
        CborValue::bigint(Sign::Negative, &[0, 0]),
        CborValue::bigint_from_i128(0),
        CborValue::bigint_from_decimal("0").expect("0"),
        CborValue::bigint_from_decimal("-0").expect("-0"),
        CborValue::bigint_from_decimal("+000").expect("+000"),
    ] {
        assert_eq!(encode_canonical(&candidate), zero_bytes);
        let parsed = candidate.decode_bigint().expect("canonical zero");
        assert!(parsed.is_zero());
        assert!(!parsed.is_negative());
        assert_eq!(parsed.sign(), Sign::NonNegative);
        assert!(parsed.magnitude_be().is_empty());
    }

    let val = CborValue::bigint(Sign::Negative, &[0x00, 0x00, 0x01, 0x00]);
    assert_eq!(encode_canonical(&val), unhex("830df5420100"));
    let decoded = val.decode_bigint().expect("valid -256");
    assert_eq!(decoded.sign(), Sign::Negative);
    assert_eq!(decoded.magnitude_be(), &[0x01, 0x00]);

    let leading_zero = decode_canonical(&unhex("830df4420001"), DecodeLimits::DEFAULT)
        .expect("syntactically valid CBOR");
    assert!(matches!(
        leading_zero.decode_bigint(),
        Err(CborError::InvalidSemanticValue(_))
    ));

    let neg_zero = decode_canonical(&unhex("830df540"), DecodeLimits::DEFAULT)
        .expect("syntactically valid CBOR");
    assert!(matches!(
        neg_zero.decode_bigint(),
        Err(CborError::InvalidSemanticValue(_))
    ));

    assert!(CborValue::bigint_from_decimal("").is_err());
    assert!(CborValue::bigint_from_decimal("-").is_err());
    assert!(CborValue::bigint_from_decimal("12a").is_err());

    let origins = BTreeMap::from([
        ("Prelude".into(), "std".into()),
        ("Big".into(), "workspace:big".into()),
    ]);
    let hash_bigint_src = |expr: &str| {
        let src = format!("module Big exposing (n)\nn : BigInt\nlet n = {expr}\n");
        let module = lower_text("Big", &src).expect("checked BigInt module");
        canonical_body(&module.items[0], &origins).expect("canonical BigInt body")
    };
    assert_eq!(
        hash_bigint_src("16n").bytes(),
        hash_bigint_src("0x10n").bytes()
    );
    assert_ne!(
        hash_bigint_src("340282366920938463463374607431768211456n").hash(),
        hash_bigint_src("0n").hash()
    );

    let hash_bigint_lit = |raw: &str| {
        canonical_body(&literal_item("n", Lit::BigInt(raw.into())), &origins)
            .expect("canonical BigInt literal body")
    };
    assert_eq!(hash_bigint_lit("0").bytes(), hash_bigint_lit("-0").bytes());
    assert_eq!(
        hash_bigint_lit("16").bytes(),
        hash_bigint_lit("0x10").bytes()
    );
    assert_ne!(
        hash_bigint_lit("340282366920938463463374607431768211456").hash(),
        hash_bigint_lit("-340282366920938463463374607431768211456").hash()
    );
}

#[test]
fn signed_zero_and_nan_canonicalization_for_f64_and_f32() {
    let f64_pos = encode_canonical(&CborValue::float64(0.0_f64));
    let f64_neg = encode_canonical(&CborValue::float64(-0.0_f64));
    assert_ne!(f64_pos, f64_neg);
    assert_ne!(blake3::hash(&f64_pos), blake3::hash(&f64_neg));
    assert_eq!(
        decode_canonical(&f64_pos, DecodeLimits::DEFAULT)
            .expect("decode +0.0")
            .decode_float64()
            .expect("f64 +0.0")
            .to_bits(),
        0.0_f64.to_bits()
    );
    assert_eq!(
        decode_canonical(&f64_neg, DecodeLimits::DEFAULT)
            .expect("decode -0.0")
            .decode_float64()
            .expect("f64 -0.0")
            .to_bits(),
        (-0.0_f64).to_bits()
    );

    let f32_pos = encode_canonical(&CborValue::float32(0.0_f32));
    let f32_neg = encode_canonical(&CborValue::float32(-0.0_f32));
    assert_ne!(f32_pos, f32_neg);
    assert_ne!(blake3::hash(&f32_pos), blake3::hash(&f32_neg));
    assert_ne!(f64_pos, f32_pos);

    let f64_nan_expected = unhex("8208487ff8000000000000");
    for nan in [
        f64::NAN,
        -f64::NAN,
        f64::from_bits(CANONICAL_F64_NAN_BITS),
        f64::from_bits(0x7ff0_0000_0000_0001),
        f64::from_bits(0xfff0_0000_0000_0001),
        f64::from_bits(0x7ff8_0000_0000_dead),
        f64::from_bits(0xfff8_cafe_babe_0001),
    ] {
        assert!(nan.is_nan());
        assert_eq!(encode_canonical(&CborValue::float64(nan)), f64_nan_expected);
    }

    let f32_nan_expected = unhex("8209447fc00000");
    for nan in [
        f32::NAN,
        -f32::NAN,
        f32::from_bits(CANONICAL_F32_NAN_BITS),
        f32::from_bits(0x7f80_0001),
        f32::from_bits(0xff80_0001),
        f32::from_bits(0x7fc0_0042),
        f32::from_bits(0xffc0_beef),
    ] {
        assert!(nan.is_nan());
        assert_eq!(encode_canonical(&CborValue::float32(nan)), f32_nan_expected);
    }

    let bad_f64_nan = decode_canonical(&unhex("820848fff8000000000001"), DecodeLimits::DEFAULT)
        .expect("raw CBOR array");
    assert!(matches!(
        bad_f64_nan.decode_float64(),
        Err(CborError::InvalidSemanticValue(_))
    ));
    let bad_f32_nan =
        decode_canonical(&unhex("820944ffc00001"), DecodeLimits::DEFAULT).expect("raw CBOR array");
    assert!(matches!(
        bad_f32_nan.decode_float32(),
        Err(CborError::InvalidSemanticValue(_))
    ));

    let origins = BTreeMap::from([("Prelude".into(), "std".into())]);
    let body_hash = |lit: Lit| {
        canonical_body(&literal_item("x", lit), &origins)
            .expect("canonical float literal body")
            .hash()
    };
    assert_ne!(body_hash(Lit::Float(0.0)), body_hash(Lit::Float(-0.0)));
    assert_ne!(body_hash(Lit::Float32(0.0)), body_hash(Lit::Float32(-0.0)));
    assert_eq!(
        body_hash(Lit::Float(f64::NAN)),
        body_hash(Lit::Float(f64::from_bits(0xfff8_cafe_babe_0001)))
    );
    assert_eq!(
        body_hash(Lit::Float32(f32::NAN)),
        body_hash(Lit::Float32(f32::from_bits(0xffc0_beef)))
    );
}

#[test]
fn nested_typed_semantic_references_round_trip_and_check_domains() {
    let type_addr = TypeHash::from_payload(&[0x00, 0xff, 0x42]);
    let action_addr = ActionKey::from_payload(&[0x00, 0xff, 0x42]);

    let payload = CborValue::try_map([
        (CborValue::from("type"), CborValue::semantic_ref(type_addr)),
        (
            CborValue::from("action_tuple"),
            CborValue::semantic_ref_tuple(action_addr),
        ),
    ])
    .expect("reference map");

    let framed = encode_frame("flick:manifest:v1", 1, &payload).expect("encode manifest frame");
    let decoded = decode_frame(&framed, "flick:manifest:v1", 1, DecodeLimits::DEFAULT)
        .expect("decode manifest frame");
    assert_eq!(
        encode_frame(&decoded.domain, decoded.schema, &decoded.payload),
        Ok(framed)
    );

    let map = decoded.payload.as_map().expect("decoded map");
    let sem_type = map
        .get(&CanonicalKey::new(CborValue::from("type")))
        .expect("type entry")
        .decode_semantic_ref()
        .expect("valid 36-byte ref");
    assert_eq!(TypeHash::try_from(sem_type), Ok(type_addr));
    assert_eq!(
        BodyHash::try_from(sem_type),
        Err(AddressError::Domain {
            expected: BodyHash::DOMAIN_TAG,
            found: TypeHash::DOMAIN_TAG,
        })
    );
    assert_eq!(
        CodeHash::try_from(sem_type),
        Err(AddressError::Domain {
            expected: CodeHash::DOMAIN_TAG,
            found: TypeHash::DOMAIN_TAG,
        })
    );

    let sem_action = map
        .get(&CanonicalKey::new(CborValue::from("action_tuple")))
        .expect("action_tuple entry")
        .decode_semantic_ref_tuple()
        .expect("valid tuple ref");
    assert_eq!(ActionKey::try_from(sem_action), Ok(action_addr));
}

#[test]
fn invalid_semantic_references_are_rejected_on_decode() {
    let valid_wire = TypeHash::from_payload(&[0x00, 0xff, 0x42]).to_wire();

    assert_eq!(
        CborValue::Bytes(valid_wire[..35].to_vec()).decode_semantic_ref(),
        Err(CborError::InvalidReference(AddressError::Length(35)))
    );
    let mut too_long = valid_wire.to_vec();
    too_long.push(0);
    assert_eq!(
        CborValue::Bytes(too_long).decode_semantic_ref(),
        Err(CborError::InvalidReference(AddressError::Length(37)))
    );

    let mut bad_protocol = valid_wire;
    bad_protocol[0] = 2;
    assert_eq!(
        CborValue::Bytes(bad_protocol.to_vec()).decode_semantic_ref(),
        Err(CborError::InvalidReference(AddressError::Protocol(2)))
    );

    let mut bad_algo = valid_wire;
    bad_algo[1] = 9;
    assert_eq!(
        CborValue::Bytes(bad_algo.to_vec()).decode_semantic_ref(),
        Err(CborError::InvalidReference(AddressError::Algorithm(9)))
    );

    let mut bad_domain = valid_wire;
    bad_domain[2] = 99;
    assert_eq!(
        CborValue::Bytes(bad_domain.to_vec()).decode_semantic_ref(),
        Err(CborError::InvalidReference(AddressError::UnknownDomain(99)))
    );

    let mut bad_schema = valid_wire;
    bad_schema[3] = 2;
    assert_eq!(
        CborValue::Bytes(bad_schema.to_vec()).decode_semantic_ref(),
        Err(CborError::InvalidReference(AddressError::Schema(2)))
    );

    assert_eq!(
        CborValue::Array(vec![
            CborValue::Unsigned(0),
            CborValue::Unsigned(1),
            CborValue::Bytes(vec![0; 32]),
        ])
        .decode_semantic_ref_tuple(),
        Err(CborError::InvalidReference(AddressError::UnknownDomain(0)))
    );
    assert_eq!(
        CborValue::Array(vec![
            CborValue::Unsigned(2),
            CborValue::Unsigned(2),
            CborValue::Bytes(vec![0; 32]),
        ])
        .decode_semantic_ref_tuple(),
        Err(CborError::InvalidReference(AddressError::Schema(2)))
    );
    assert!(matches!(
        CborValue::Array(vec![
            CborValue::Unsigned(2),
            CborValue::Unsigned(1),
            CborValue::Bytes(vec![0; 31]),
        ])
        .decode_semantic_ref_tuple(),
        Err(CborError::InvalidSemanticValue(_))
    ));
    assert!(matches!(
        CborValue::Unsigned(42).decode_semantic_ref(),
        Err(CborError::InvalidSemanticValue(_))
    ));
}
