//! Tests for `Session::inlay_hints` UTF-16 positioning and inferred type labels.

use serde_json::Value;

use crate::Session;

fn json(raw: &str) -> Value {
    serde_json::from_str(raw).unwrap_or_else(|err| panic!("invalid json `{raw}`: {err}"))
}

#[test]
fn inlay_hints_return_inferred_types_with_utf16_offsets() {
    // "é" (2B/1u) + "𝄞" (4B/2u) + "п" (2B/1u) => 4 fewer UTF-16 units than UTF-8 bytes.
    let source = "\
module Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  let prefix = \"é𝄞п\"
  let total = [1, 2, 3]
    |> List.map (* 2)
    |> List.length
  Platform.stdout_line \"\\{prefix}: \\{show total}\"
";
    let mut session = Session::new();
    assert_eq!(json(&session.update(source)), Value::Array(Vec::new()));

    let hints = json(&session.inlay_hints());
    let list = hints.as_array().expect("inlay hints array");
    let total_hint = list
        .iter()
        .find(|h| {
            let at = usize::try_from(h["at"].as_u64().expect("at")).expect("offset");
            let before = source_before(source, at);
            before.ends_with("let total")
        })
        .unwrap_or_else(|| panic!("expected inlay hint for `let total` in {hints}"));
    assert_eq!(total_hint["label"], ": Int");
    let expected_byte = source.find("let total").expect("total") + "let total".len();
    let expected_utf16 = source[..expected_byte]
        .chars()
        .map(char::len_utf16)
        .sum::<usize>();
    assert_eq!(
        usize::try_from(total_hint["at"].as_u64().expect("at")).expect("offset"),
        expected_utf16
    );
    assert!(
        list.iter()
            .any(|h| h["label"].as_str().is_some_and(|l| l.contains("List Int"))),
        "expected pipeline stage inlay hint in {hints}"
    );
}

fn source_before(source: &str, at: usize) -> String {
    let mut units = 0;
    for (byte, ch) in source.char_indices() {
        if units == at {
            return source[..byte].to_owned();
        }
        units += ch.len_utf16();
    }
    if units == at {
        source.to_owned()
    } else {
        String::new()
    }
}
