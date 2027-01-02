use std::collections::BTreeMap;
use std::fmt::Write as _;

use flick_ir::{Expr, ExprKind, IrType, Item, ItemKind, Lit, TypeInterner};
use serde::Deserialize;

use super::{
    AddressError, CanonicalBigInt, CanonicalKey, CborError, CborValue, DecodeLimits, DecodedFrame,
    FrameError, LimitKind, SemanticRef, canonical_body, decode_canonical, decode_frame,
    encode_canonical, encode_frame,
};
use crate::source::{FileId, Span};

mod negative;
mod vectors;
mod verify;

const _: () = {
    const fn assert_send_sync<T: Send + Sync + 'static>() {}
    assert_send_sync::<AddressError>();
    assert_send_sync::<SemanticRef>();
    assert_send_sync::<CborError>();
    assert_send_sync::<FrameError>();
    assert_send_sync::<LimitKind>();
    assert_send_sync::<DecodeLimits>();
    assert_send_sync::<DecodedFrame>();
    assert_send_sync::<CanonicalBigInt>();
    assert_send_sync::<CanonicalKey>();
    assert_send_sync::<CborValue>();
};

fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(out, "{byte:02x}").expect("write to String");
    }
    out
}

fn unhex(text: &str) -> Vec<u8> {
    assert_eq!(text.len() % 2, 0, "even hex length for `{text}`");
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).expect("valid hex byte"))
        .collect()
}

fn blake3_hex(bytes: &[u8]) -> String {
    blake3::hash(bytes).to_hex().to_string()
}

fn literal_item(name: &str, lit: Lit) -> Item {
    let span = Span::new(FileId::default(), 0, 0);
    Item {
        kind: ItemKind::Value {
            name: name.into(),
            type_params: vec![],
            dicts: vec![],
            dict_constraints: vec![],
            ty: None,
            inline: None,
            optimize: None,
            body: Expr {
                kind: ExprKind::Lit(lit),
                ty: None,
                span,
            },
        },
        span,
    }
}

#[derive(Deserialize)]
struct D04Vectors {
    profile: String,
    positive: Vec<PositiveVector>,
    negative: Vec<NegativeVector>,
}

#[derive(Deserialize)]
struct PositiveVector {
    name: String,
    hex: String,
    blake3: String,
}

#[derive(Deserialize)]
struct NegativeVector {
    name: String,
    hex: String,
    error: String,
}

#[derive(Deserialize)]
struct V1Vector {
    body: String,
    group: String,
}

#[test]
fn round_trip_and_byte_invariance_across_all_value_kinds() {
    let nested_map = CborValue::try_map([
        (
            CborValue::Array(vec![CborValue::from(100_u32)]),
            CborValue::from("array-key"),
        ),
        (CborValue::from("aa"), CborValue::Null),
        (CborValue::from("z"), CborValue::Bool(true)),
        (CborValue::from(-1_i32), CborValue::Bool(false)),
        (CborValue::from(10_u32), CborValue::Bytes(vec![0, 1, 255])),
    ])
    .expect("distinct canonical keys");

    let values = [
        CborValue::Unsigned(0),
        CborValue::Unsigned(23),
        CborValue::Unsigned(24),
        CborValue::Unsigned(u64::from(u8::MAX)),
        CborValue::Unsigned(u64::from(u8::MAX) + 1),
        CborValue::Unsigned(u64::from(u16::MAX)),
        CborValue::Unsigned(u64::from(u16::MAX) + 1),
        CborValue::Unsigned(u64::from(u32::MAX)),
        CborValue::Unsigned(u64::from(u32::MAX) + 1),
        CborValue::Unsigned(i64::MAX.unsigned_abs()),
        CborValue::Unsigned(u64::MAX),
        CborValue::from_i64(-1),
        CborValue::from_i64(-24),
        CborValue::from_i64(-25),
        CborValue::from_i64(-256),
        CborValue::from_i64(-257),
        CborValue::from_i64(-65_536),
        CborValue::from_i64(-65_537),
        CborValue::from_i64(-4_294_967_296),
        CborValue::from_i64(-4_294_967_297),
        CborValue::from_i64(i64::MIN),
        CborValue::Negative(u64::MAX),
        CborValue::Bytes(vec![]),
        CborValue::Bytes(vec![0xab; 23]),
        CborValue::Bytes(vec![0xcd; 24]),
        CborValue::Bytes(vec![0xef; 256]),
        CborValue::Text(String::new()),
        CborValue::Text("flick:body:v1".into()),
        CborValue::Text("Привет, мир! 🦀 日本語".into()),
        CborValue::Text("\u{00e9}".into()),
        CborValue::Text("e\u{0301}".into()),
        CborValue::Array(vec![]),
        CborValue::Map(BTreeMap::new()),
        CborValue::Bool(false),
        CborValue::Bool(true),
        CborValue::Null,
        CborValue::Array(vec![
            CborValue::from_i32(-42),
            CborValue::float64(1.5),
            CborValue::float32(-0.0),
            CborValue::bigint_from_i128(i128::MIN),
            nested_map,
        ]),
    ];

    for value in &values {
        let encoded = encode_canonical(value);
        let decoded = decode_canonical(&encoded, DecodeLimits::DEFAULT)
            .unwrap_or_else(|err| panic!("failed to decode {value:?}: {err}"));
        assert_eq!(&decoded, value, "value round-trip mismatch");
        assert_eq!(
            encode_canonical(&decoded),
            encoded,
            "byte-for-byte re-encode mismatch"
        );
    }

    assert_ne!(
        encode_canonical(&CborValue::from("\u{00e9}")),
        encode_canonical(&CborValue::from("e\u{0301}"))
    );
    assert_eq!(CborValue::from_i64(i64::MIN).as_i64(), Some(i64::MIN));
    assert_eq!(CborValue::from_i64(i64::MAX).as_i64(), Some(i64::MAX));
    assert_eq!(CborValue::from_i64(-1).as_i64(), Some(-1));
    assert_eq!(CborValue::from_i64(0).as_i64(), Some(0));
    assert_eq!(CborValue::Unsigned(u64::MAX).as_i64(), None);
    assert_eq!(CborValue::Negative(u64::MAX).as_i64(), None);
}

#[test]
fn published_v1_vectors_decode_and_reencode_byte_for_byte() {
    let examples: Vec<V1Vector> =
        serde_json::from_str(include_str!("../../../../tests/semantic-identity/v1.json"))
            .expect("published v1 vectors");
    for example in examples {
        let body_bytes = unhex(&example.body);
        let body_frame = decode_frame(&body_bytes, "flick:body:v1", 1, DecodeLimits::DEFAULT)
            .expect("decode v1 body frame");
        assert_eq!(body_frame.schema, 1);
        let reencoded_body =
            encode_frame(&body_frame.domain, body_frame.schema, &body_frame.payload)
                .expect("re-encode v1 body frame");
        assert_eq!(reencoded_body, body_bytes);

        let group_bytes = unhex(&example.group);
        let group_frame = decode_frame(
            &group_bytes,
            "flick:code-group:v1",
            1,
            DecodeLimits::DEFAULT,
        )
        .expect("decode v1 code-group frame");
        assert_eq!(group_frame.schema, 1);
        let reencoded_group = encode_frame(
            &group_frame.domain,
            group_frame.schema,
            &group_frame.payload,
        )
        .expect("re-encode v1 group frame");
        assert_eq!(reencoded_group, group_bytes);
    }
}

#[test]
fn map_insertion_order_does_not_affect_bytes_or_digest() {
    let pairs = [
        (CborValue::from(10_u32), CborValue::from(1_u32)),
        (CborValue::from(100_u32), CborValue::from(2_u32)),
        (CborValue::from(-1_i32), CborValue::from(3_u32)),
        (CborValue::from("z"), CborValue::from(4_u32)),
        (CborValue::from("aa"), CborValue::from(5_u32)),
        (
            CborValue::Array(vec![CborValue::from(100_u32)]),
            CborValue::from(6_u32),
        ),
        (
            CborValue::Array(vec![CborValue::from(-1_i32)]),
            CborValue::from(7_u32),
        ),
        (CborValue::Bool(false), CborValue::from(8_u32)),
    ];

    let baseline = encode_canonical(&CborValue::try_map(pairs.clone()).expect("canonical map"));
    let baseline_digest = blake3::hash(&baseline);

    let mut permutations: Vec<Vec<(CborValue, CborValue)>> = Vec::new();
    permutations.push(pairs.iter().cloned().rev().collect());
    for shift in 1..pairs.len() {
        let mut rotated = pairs.to_vec();
        rotated.rotate_left(shift);
        permutations.push(rotated);
    }
    let interleaved: Vec<_> = pairs
        .iter()
        .step_by(2)
        .chain(pairs.iter().skip(1).step_by(2))
        .cloned()
        .collect();
    permutations.push(interleaved);

    for perm in permutations {
        let map = CborValue::try_map(perm).expect("unique permuted keys");
        let bytes = encode_canonical(&map);
        assert_eq!(bytes, baseline);
        assert_eq!(blake3::hash(&bytes), baseline_digest);
    }
}

#[test]
fn type_interner_insertion_order_does_not_affect_canonical_body() {
    let build_with_interner = |reverse_distractors: bool| {
        let mut interner = TypeInterner::new();
        let distractors = [
            IrType::Named {
                module: "Extra".into(),
                name: "Alpha".into(),
                args: vec![],
            },
            IrType::Named {
                module: "Extra".into(),
                name: "Beta".into(),
                args: vec![],
            },
            IrType::Named {
                module: "Extra".into(),
                name: "Gamma".into(),
                args: vec![],
            },
        ];
        if reverse_distractors {
            for ty in distractors.into_iter().rev() {
                let _ = interner.intern(ty);
            }
        } else {
            for ty in distractors {
                let _ = interner.intern(ty);
            }
        }
        let int_ty = interner.intern(IrType::Named {
            module: "Prelude".into(),
            name: "Int".into(),
            args: vec![],
        });
        let pair_ty = interner.intern(IrType::Tuple(vec![int_ty.clone(), int_ty.clone()]));
        let span = Span::new(FileId::default(), 0, 0);
        let item = Item {
            kind: ItemKind::Value {
                name: "pair".into(),
                type_params: vec![],
                dicts: vec![],
                dict_constraints: vec![],
                ty: Some(pair_ty.clone()),
                inline: None,
                optimize: None,
                body: Expr {
                    kind: ExprKind::Tuple(vec![
                        Expr {
                            kind: ExprKind::Lit(Lit::Int(7)),
                            ty: Some(int_ty.clone()),
                            span,
                        },
                        Expr {
                            kind: ExprKind::Lit(Lit::Int(8)),
                            ty: Some(int_ty),
                            span,
                        },
                    ]),
                    ty: Some(pair_ty),
                    span,
                },
            },
            span,
        };
        let origins = if reverse_distractors {
            BTreeMap::from([
                ("Prelude".into(), "std".into()),
                ("Other".into(), "pkg:other".into()),
            ])
        } else {
            BTreeMap::from([
                ("Other".into(), "pkg:other".into()),
                ("Prelude".into(), "std".into()),
            ])
        };
        canonical_body(&item, &origins).expect("canonical pair body")
    };

    let forward = build_with_interner(false);
    let reversed = build_with_interner(true);
    assert_eq!(forward.bytes(), reversed.bytes());
    assert_eq!(forward.hash(), reversed.hash());
}
