use super::*;
#[cfg(feature = "json")]
use std::str;

#[cfg(feature = "json")]
#[derive(serde::Deserialize)]
struct WireCase {
    name: String,
    input: String,
    json: String,
    cbor: String,
}

#[cfg(feature = "json")]
#[test]
fn expression_wire_bytes_keep_the_external_tag_and_field_order() {
    // Fixed wire examples, including the fields omitted by the IR schema.
    let cases: Vec<WireCase> =
        serde_json::from_str(include_str!("expr_wire.json")).expect("wire contract fixtures");
    for case in cases {
        let value: ExprKind = serde_json::from_str(&case.input).expect("expression fixture");
        assert_eq!(
            serde_json::to_string(&value).expect("JSON"),
            case.json,
            "{}",
            case.name
        );
        let mut bytes = Vec::new();
        ciborium::into_writer(&value, &mut bytes).expect("CBOR");
        let expected: Vec<_> = case
            .cbor
            .as_bytes()
            .as_chunks::<2>()
            .0
            .iter()
            .map(|pair| {
                let hex = str::from_utf8(pair).expect("hex digits");
                u8::from_str_radix(hex, 16).expect("a byte")
            })
            .collect();
        assert_eq!(bytes, expected, "{}", case.name);
    }
}

#[test]
fn serializing_a_deep_binary_expression_uses_the_default_test_stack() {
    let mut p = program(1.0);
    let ItemKind::Value { body, .. } = &mut p.modules[0].items[0].kind else {
        unreachable!("the fixture contains a value");
    };
    for _ in 0..256 {
        let span = body.span;
        let left = mem::replace(body, Expr::new(ExprKind::Lit(Lit::Unit), span));
        *body = Expr::new(
            ExprKind::Binary(
                crate::BinOp::Arith(crate::Arith::Add, crate::Num::Int),
                Box::new(left),
                Box::new(Expr::new(ExprKind::Lit(Lit::Int(1)), span)),
            ),
            span,
        );
    }
    let bytes = p.to_cbor();
    assert!(!bytes.is_empty());
}
