use std::collections::BTreeMap;
use std::fmt::Write as _;

use serde::Deserialize;

use super::{canonical_body, visit_code_groups};
use crate::ir::tests::lower_text;

#[derive(Deserialize)]
struct Vector {
    value: i32,
    body: String,
    body_hash: String,
    group: String,
    group_hash: String,
}

pub(super) fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        write!(out, "{byte:02x}").expect("write hex byte to String");
    }
    out
}

pub(super) fn unhex(text: &str) -> Vec<u8> {
    assert_eq!(text.len() % 2, 0, "even hex length required for `{text}`");
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).expect("valid hex byte"))
        .collect()
}

#[test]
fn published_semantic_hash_vectors() {
    let examples: Vec<Vector> =
        serde_json::from_str(include_str!("../../../../tests/semantic-identity/v1.json"))
            .expect("published vectors");
    let origins = BTreeMap::from([
        ("Prelude".into(), "std".into()),
        ("Vectors".into(), "workspace:vectors".into()),
    ]);
    for vector in examples {
        let source = format!(
            "module Vectors exposing (answer)\nanswer : Int\nlet answer = {}\n",
            vector.value
        );
        let module = lower_text("Vectors", &source).expect("checked golden source");
        let [item] = &module.items[..] else {
            panic!("expected exactly one declaration");
        };
        let local = canonical_body(item, &origins).expect("canonical integer body");
        assert_eq!(hex(local.bytes()), vector.body);
        assert_eq!(hex(local.hash().as_bytes()), vector.body_hash);
        let mut groups = 0;
        let refs = visit_code_groups(&[module], &origins, |hash, bytes| {
            groups += 1;
            assert_eq!(hex(bytes), vector.group);
            assert_eq!(hex(hash.as_bytes()), vector.group_hash);
        });
        assert_eq!(groups, 1);
        assert_eq!(refs.len(), 1);
    }
}
