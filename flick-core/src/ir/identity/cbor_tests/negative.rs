use super::{D04Vectors, unhex};
use crate::ir::identity::{
    CborError, CborValue, DecodeLimits, DecodedFrame, FrameError, LimitKind, decode_canonical,
    decode_frame, encode_canonical, encode_frame,
};

#[test]
fn pinned_d04_negative_vectors_are_rejected_before_admission() {
    let fixture: D04Vectors = serde_json::from_str(include_str!(
        "../../../../../tests/semantic-identity/cbor-d04-v1.json"
    ))
    .expect("d04 vectors fixture");

    for vector in &fixture.negative {
        let bytes = unhex(&vector.hex);
        let err = decode_canonical(&bytes, DecodeLimits::DEFAULT).expect_err(&format!(
            "negative vector `{}` must be rejected",
            vector.name
        ));
        let matches_expected = match vector.error.as_str() {
            "non_canonical_head" => matches!(err, CborError::NonCanonicalHead { .. }),
            "indefinite_length" => matches!(err, CborError::IndefiniteLength { .. }),
            "invalid_additional_info" => matches!(err, CborError::InvalidAdditionalInfo { .. }),
            "unsupported_item" => matches!(err, CborError::UnsupportedItem { .. }),
            "invalid_utf8" => matches!(err, CborError::InvalidUtf8 { .. }),
            "duplicate_key" => matches!(err, CborError::DuplicateKey),
            "unsorted_map_key" => matches!(err, CborError::UnsortedMapKey { .. }),
            "trailing_bytes" => matches!(err, CborError::TrailingBytes { .. }),
            "unexpected_eof" => matches!(err, CborError::UnexpectedEof),
            "limit_exceeded_items" => {
                matches!(err, CborError::LimitExceeded(LimitKind::Items { .. }))
            }
            "limit_exceeded_bytes" => {
                matches!(err, CborError::LimitExceeded(LimitKind::Bytes { .. }))
            }
            other => panic!("unknown expected error tag `{other}`"),
        };
        assert!(
            matches_expected,
            "negative vector `{}` expected `{}` but got `{err:?}`",
            vector.name, vector.error
        );
    }
}

#[test]
fn negative_admission_rejects_ambiguous_and_malformed_framing() {
    let valid_frame =
        encode_frame("flick:body:v1", 1, &CborValue::Null).expect("valid minimal frame");
    let mut with_trailing = valid_frame.clone();
    with_trailing.push(0x00);
    assert!(matches!(
        decode_frame(&with_trailing, "flick:body:v1", 1, DecodeLimits::DEFAULT),
        Err(FrameError::Cbor(CborError::TrailingBytes {
            trailing: 1,
            ..
        }))
    ));

    let mut concatenated = valid_frame.clone();
    concatenated.extend_from_slice(&valid_frame);
    assert!(matches!(
        decode_frame(&concatenated, "flick:body:v1", 1, DecodeLimits::DEFAULT),
        Err(FrameError::Cbor(CborError::TrailingBytes { .. }))
    ));

    for bad_structure in [
        encode_canonical(&CborValue::Unsigned(1)),
        encode_canonical(&CborValue::Array(vec![
            CborValue::from("flick:body:v1"),
            CborValue::from(1_u32),
        ])),
        encode_canonical(&CborValue::Array(vec![
            CborValue::from("flick:body:v1"),
            CborValue::from(1_u32),
            CborValue::Null,
            CborValue::Null,
        ])),
        encode_canonical(&CborValue::Array(vec![
            CborValue::from(""),
            CborValue::from(1_u32),
            CborValue::Null,
        ])),
        encode_canonical(&CborValue::Array(vec![
            CborValue::from(1_u32),
            CborValue::from(1_u32),
            CborValue::Null,
        ])),
        encode_canonical(&CborValue::Array(vec![
            CborValue::from("flick:body:v1"),
            CborValue::from(-1_i32),
            CborValue::Null,
        ])),
    ] {
        assert_eq!(
            decode_frame(&bad_structure, "flick:body:v1", 1, DecodeLimits::DEFAULT),
            Err(FrameError::InvalidStructure)
        );
    }

    assert_eq!(
        decode_frame(
            &valid_frame,
            "flick:code-group:v1",
            1,
            DecodeLimits::DEFAULT
        ),
        Err(FrameError::UnknownDomain {
            expected: "flick:code-group:v1".into(),
            found: "flick:body:v1".into(),
        })
    );

    assert!(encode_frame("flick:body:v1", 0, &CborValue::Null).is_err());
    assert!(encode_frame("", 1, &CborValue::Null).is_err());
    let schema_zero_bytes = encode_canonical(&CborValue::Array(vec![
        CborValue::from("flick:body:v1"),
        CborValue::Unsigned(0),
        CborValue::Null,
    ]));
    assert_eq!(
        decode_frame(
            &schema_zero_bytes,
            "flick:body:v1",
            1,
            DecodeLimits::DEFAULT
        ),
        Err(FrameError::UnknownSchema {
            domain: "flick:body:v1".into(),
            found: 0,
            max_supported: 1,
        })
    );
}

#[test]
fn negative_admission_rejects_bad_maps_heads_tags_utf8_and_eof() {
    assert_eq!(
        CborValue::try_map([
            (CborValue::from("dup"), CborValue::from(1_u32)),
            (CborValue::from("dup"), CborValue::from(2_u32)),
        ]),
        Err(CborError::DuplicateKey)
    );
    assert_eq!(
        decode_canonical(&unhex("a2810100810101"), DecodeLimits::DEFAULT),
        Err(CborError::DuplicateKey)
    );
    assert!(matches!(
        decode_canonical(&unhex("a220000001"), DecodeLimits::DEFAULT),
        Err(CborError::UnsortedMapKey { .. })
    ));

    for non_minimal in ["1817", "1900ff", "5800", "780161", "b800"] {
        assert!(
            matches!(
                decode_canonical(&unhex(non_minimal), DecodeLimits::DEFAULT),
                Err(CborError::NonCanonicalHead { .. })
            ),
            "expected NonCanonicalHead for {non_minimal}"
        );
    }
    for reserved in ["1d", "1e", "1f", "3f", "dc", "fc", "fd", "fe"] {
        assert!(
            matches!(
                decode_canonical(&unhex(reserved), DecodeLimits::DEFAULT),
                Err(CborError::InvalidAdditionalInfo { .. })
            ),
            "expected InvalidAdditionalInfo for {reserved}"
        );
    }
    for unsupported in ["e0", "f820", "c060"] {
        assert!(
            matches!(
                decode_canonical(&unhex(unsupported), DecodeLimits::DEFAULT),
                Err(CborError::UnsupportedItem { .. })
            ),
            "expected UnsupportedItem for {unsupported}"
        );
    }
    assert!(matches!(
        decode_canonical(&unhex("62c0af"), DecodeLimits::DEFAULT),
        Err(CborError::InvalidUtf8 { .. })
    ));
    for truncated in ["", "18", "1901", "1a0001", "1b00", "6361", "8201", "a101"] {
        assert_eq!(
            decode_canonical(&unhex(truncated), DecodeLimits::DEFAULT),
            Err(CborError::UnexpectedEof),
            "expected UnexpectedEof for `{truncated}`"
        );
    }
}

#[test]
fn negative_admission_enforces_decode_limits_without_allocating() {
    let tight_bytes = DecodeLimits {
        max_bytes: 4,
        ..DecodeLimits::DEFAULT
    };
    assert_eq!(
        decode_canonical(&[0x45, 1, 2, 3, 4, 5], tight_bytes),
        Err(CborError::LimitExceeded(LimitKind::Bytes {
            limit: 4,
            actual: 6,
        }))
    );

    let tight_depth = DecodeLimits {
        max_depth: 2,
        ..DecodeLimits::DEFAULT
    };
    let depth_2 = encode_canonical(&CborValue::Array(vec![CborValue::Array(vec![
        CborValue::Unsigned(0),
    ])]));
    assert!(decode_canonical(&depth_2, tight_depth).is_ok());
    let depth_3 = encode_canonical(&CborValue::Array(vec![CborValue::Array(vec![
        CborValue::Array(vec![CborValue::Unsigned(0)]),
    ])]));
    assert_eq!(
        decode_canonical(&depth_3, tight_depth),
        Err(CborError::LimitExceeded(LimitKind::Depth { limit: 2 }))
    );
    assert_eq!(
        decode_canonical(
            &[0x80],
            DecodeLimits {
                max_depth: 0,
                ..DecodeLimits::DEFAULT
            }
        ),
        Err(CborError::LimitExceeded(LimitKind::Depth { limit: 0 }))
    );
    assert_eq!(
        decode_canonical(
            &[0x00],
            DecodeLimits {
                max_depth: 0,
                ..DecodeLimits::DEFAULT
            }
        ),
        Ok(CborValue::Unsigned(0))
    );

    let four_items = encode_canonical(&CborValue::Array(vec![
        CborValue::Unsigned(1),
        CborValue::Unsigned(2),
        CborValue::Unsigned(3),
    ]));
    assert_eq!(
        decode_canonical(
            &four_items,
            DecodeLimits {
                max_items: 3,
                ..DecodeLimits::DEFAULT
            }
        ),
        Err(CborError::LimitExceeded(LimitKind::Items { limit: 3 }))
    );
    assert!(
        decode_canonical(
            &four_items,
            DecodeLimits {
                max_items: 4,
                ..DecodeLimits::DEFAULT
            }
        )
        .is_ok()
    );

    for (bytes, expect_items) in [
        (unhex("9bffffffffffffffff"), true),
        (unhex("bbffffffffffffffff"), true),
        (unhex("5bffffffffffffffff"), false),
        (unhex("7bffffffffffffffff"), false),
    ] {
        let err = decode_canonical(&bytes, DecodeLimits::DEFAULT).expect_err("must reject header");
        if expect_items {
            assert!(matches!(
                err,
                CborError::LimitExceeded(LimitKind::Items { .. })
            ));
        } else {
            assert!(matches!(
                err,
                CborError::LimitExceeded(LimitKind::Bytes { .. })
            ));
        }
    }
}

const MIGRATION_DOMAIN: &str = "flick:fact:v1";

#[derive(Debug, Eq, PartialEq)]
struct FactRecordV2 {
    name: String,
    score: u64,
    tier: String,
}

fn decode_fact_v2_with_migration(
    bytes: &[u8],
    limits: DecodeLimits,
) -> Result<FactRecordV2, FrameError> {
    let DecodedFrame {
        schema, payload, ..
    } = decode_frame(bytes, MIGRATION_DOMAIN, 2, limits)?;
    let items = payload.as_array().ok_or(FrameError::InvalidStructure)?;
    match schema {
        1 => {
            let [name, score] = items else {
                return Err(FrameError::InvalidStructure);
            };
            Ok(FactRecordV2 {
                name: name
                    .as_str()
                    .ok_or(FrameError::InvalidStructure)?
                    .to_owned(),
                score: score.as_u64().ok_or(FrameError::InvalidStructure)?,
                tier: "legacy".to_owned(),
            })
        }
        2 => {
            let [name, score, tier] = items else {
                return Err(FrameError::InvalidStructure);
            };
            Ok(FactRecordV2 {
                name: name
                    .as_str()
                    .ok_or(FrameError::InvalidStructure)?
                    .to_owned(),
                score: score.as_u64().ok_or(FrameError::InvalidStructure)?,
                tier: tier
                    .as_str()
                    .ok_or(FrameError::InvalidStructure)?
                    .to_owned(),
            })
        }
        other => Err(FrameError::UnknownSchema {
            domain: MIGRATION_DOMAIN.to_owned(),
            found: u64::from(other),
            max_supported: 2,
        }),
    }
}

#[test]
fn schema_migration_rejects_future_schema_and_upgrades_v1_to_v2() {
    let v1_bytes = encode_frame(
        MIGRATION_DOMAIN,
        1,
        &CborValue::Array(vec![CborValue::from("inlining"), CborValue::Unsigned(42)]),
    )
    .expect("encode v1 fact");
    let v2_bytes = encode_frame(
        MIGRATION_DOMAIN,
        2,
        &CborValue::Array(vec![
            CborValue::from("inlining"),
            CborValue::Unsigned(42),
            CborValue::from("certified"),
        ]),
    )
    .expect("encode v2 fact");
    let v3_bytes = encode_frame(MIGRATION_DOMAIN, 3, &CborValue::Null).expect("encode v3 fact");

    assert!(decode_frame(&v1_bytes, MIGRATION_DOMAIN, 1, DecodeLimits::DEFAULT).is_ok());
    assert_eq!(
        decode_frame(&v2_bytes, MIGRATION_DOMAIN, 1, DecodeLimits::DEFAULT),
        Err(FrameError::UnknownSchema {
            domain: MIGRATION_DOMAIN.to_owned(),
            found: 2,
            max_supported: 1,
        })
    );

    assert_eq!(
        decode_fact_v2_with_migration(&v1_bytes, DecodeLimits::DEFAULT),
        Ok(FactRecordV2 {
            name: "inlining".into(),
            score: 42,
            tier: "legacy".into(),
        })
    );
    assert_eq!(
        decode_fact_v2_with_migration(&v2_bytes, DecodeLimits::DEFAULT),
        Ok(FactRecordV2 {
            name: "inlining".into(),
            score: 42,
            tier: "certified".into(),
        })
    );
    assert_eq!(
        decode_fact_v2_with_migration(&v3_bytes, DecodeLimits::DEFAULT),
        Err(FrameError::UnknownSchema {
            domain: MIGRATION_DOMAIN.to_owned(),
            found: 3,
            max_supported: 2,
        })
    );

    let v2_domain_bytes =
        encode_frame("flick:fact:v2", 2, &CborValue::Null).expect("encode v2 domain");
    assert_eq!(
        decode_fact_v2_with_migration(&v2_domain_bytes, DecodeLimits::DEFAULT),
        Err(FrameError::UnknownDomain {
            expected: MIGRATION_DOMAIN.to_owned(),
            found: "flick:fact:v2".to_owned(),
        })
    );
}
