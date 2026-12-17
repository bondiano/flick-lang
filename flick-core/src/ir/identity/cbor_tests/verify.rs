//! The walk that verifies without building values accepts exactly what the
//! decoder accepts, and fails with the decoder's error.

use super::super::cbor::{verify_canonical, verify_frame};
use super::{
    CborValue, DecodeLimits, decode_canonical, decode_frame, encode_canonical, encode_frame, hex,
    unhex,
};

const LIMITS: [DecodeLimits; 4] = [
    DecodeLimits::DEFAULT,
    DecodeLimits {
        max_depth: 2,
        ..DecodeLimits::DEFAULT
    },
    DecodeLimits {
        max_items: 3,
        ..DecodeLimits::DEFAULT
    },
    DecodeLimits {
        max_bytes: 4,
        ..DecodeLimits::DEFAULT
    },
];

fn agree(bytes: &[u8]) {
    for limits in LIMITS {
        assert_eq!(
            verify_canonical(bytes, limits),
            decode_canonical(bytes, limits).map(drop),
            "{} under {limits:?}",
            hex(bytes)
        );
    }
}

#[test]
fn the_walk_rejects_what_the_decoder_rejects() {
    let groups = [
        // accepted
        "00 17 1818 190100 1a00010000 1b0000000100000000 20 3818 40 4101 60 6161 80 83010203 \
         8181818100 a0 a2616101616202 f4 f5 f6",
        // non-minimal heads
        "1817 1900ff 1a0000ffff 1b00000000ffffffff 5800 7801",
        // reserved, indefinite and unsupported items
        "1c 1f 5f 7f 9f bf c0 d8 dc f7 f8ff f93c00 fa3f800000 fb3ff0000000000000 fc ff",
        // text, maps, lengths and the end of input
        "62c0af a2616201616101 a2616101616102 a2810100810101 a220000001 0000 8201 4201 \
         9a00010000 a1",
    ];
    agree(&[]);
    for case in groups.iter().flat_map(|group| group.split_whitespace()) {
        agree(&unhex(case));
    }
}

#[test]
fn the_walk_agrees_on_every_single_byte_change_and_truncation() {
    let nested = CborValue::try_map([
        (
            CborValue::from("bytes"),
            CborValue::Bytes(vec![0, 1, 2, 255]),
        ),
        (
            CborValue::from("list"),
            CborValue::Array(vec![
                CborValue::from(-300_i32),
                CborValue::from(70_000_i32),
                CborValue::Array(vec![CborValue::Bool(true), CborValue::Null]),
                CborValue::from("é"),
            ]),
        ),
        (CborValue::from(7_i32), CborValue::Array(Vec::new())),
    ])
    .expect("a map");
    let bytes = encode_canonical(&nested);
    agree(&bytes);
    for at in 0..bytes.len() {
        agree(&bytes[..at]);
        for mask in [0x01, 0x02, 0x10, 0x20, 0x40, 0x80, 0xff] {
            let mut changed = bytes.clone();
            changed[at] ^= mask;
            agree(&changed);
        }
    }
}

#[test]
fn the_frame_walk_rejects_what_the_frame_decoder_rejects() {
    let payload = CborValue::Array(vec![CborValue::from("x")]);
    let frame = |items: Vec<CborValue>| encode_canonical(&CborValue::Array(items));
    let cases = [
        encode_frame("flick:type:v1", 1, &payload).expect("a frame"),
        encode_frame("flick:body:v1", 1, &payload).expect("a frame"),
        frame(vec![
            "flick:type:v1".into(),
            CborValue::Unsigned(0),
            payload.clone(),
        ]),
        frame(vec![
            "flick:type:v1".into(),
            CborValue::Unsigned(2),
            payload.clone(),
        ]),
        frame(vec![
            "flick:type:v1".into(),
            CborValue::Negative(0),
            payload.clone(),
        ]),
        frame(vec!["".into(), CborValue::Unsigned(1), payload.clone()]),
        frame(vec![
            CborValue::Unsigned(1),
            CborValue::Unsigned(1),
            payload.clone(),
        ]),
        frame(vec!["flick:type:v1".into(), CborValue::Unsigned(1)]),
        encode_canonical(&payload),
        unhex("83"),
    ];
    for bytes in cases {
        for limits in LIMITS {
            assert_eq!(
                verify_frame(&bytes, "flick:type:v1", 1, limits),
                decode_frame(&bytes, "flick:type:v1", 1, limits).map(drop),
                "{} under {limits:?}",
                hex(&bytes)
            );
        }
    }
}
