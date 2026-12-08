//! Tests for REPL engine selection (`*_with_engine`) and manual `WireValue`
//! JSON parsing/formatting.

use serde_json::Value;

use super::ReplSession;
use super::wire_value::format_repl_value_inner;

fn json(text: &str) -> Value {
    serde_json::from_str(text).expect("valid JSON")
}

#[test]
fn with_engine_methods_select_targets_and_reject_invalid_engine() {
    let mut wasm = ReplSession::new();

    let vm_only = json(&wasm.submit_with_engine("1 + 1", "vm"));
    assert_eq!(vm_only["ok"], true, "{vm_only}");
    assert!(vm_only["vm"]["memory_ir_cbor_b64"].is_string());
    assert!(vm_only["js"].is_null());
    assert!(vm_only["js_request"].is_null());

    let js_only = json(&wasm.submit_with_engine("let x = 2", "js"));
    assert_eq!(js_only["ok"], true, "{js_only}");
    assert!(js_only["vm"].is_null());
    assert!(js_only["js"]["code"].is_string());

    let both = json(&wasm.submit_with_engine("x + 3", "both"));
    assert_eq!(both["ok"], true, "{both}");
    assert!(both["vm"]["memory_ir_cbor_b64"].is_string());
    assert!(both["js"]["code"].is_string());

    // Mixed js + vm drop_last pops js_phrase_paths only for js-emitted phrases.
    let paths_before = wasm.js_phrase_paths.len();
    let vm_extra = json(&wasm.submit_with_engine("let y = 9", "vm"));
    assert_eq!(vm_extra["ok"], true);
    assert_eq!(wasm.js_phrase_paths.len(), paths_before);
    assert!(wasm.drop_last());
    assert_eq!(wasm.js_phrase_paths.len(), paths_before);
    assert!(wasm.drop_last());
    assert_eq!(wasm.js_phrase_paths.len(), paths_before - 1);

    // Command phrases with engine selection.
    assert_eq!(
        json(&wasm.submit_with_engine("effect Ask =\n  ask : Unit ->{} Int", "both"))["ok"],
        true
    );
    let h_vm = json(&wasm.submit_handle_with_engine("(try _ () with | Ask.ask () -> 42)", "vm"));
    assert_eq!(h_vm["ok"], true, "{h_vm}");
    assert!(h_vm["vm"]["memory_ir_cbor_b64"].is_string());
    assert!(h_vm["js"].is_null());

    let p_js = json(&wasm.submit_provide_with_engine("Layer.empty", "js"));
    assert_eq!(p_js["ok"], true, "{p_js}");
    assert!(p_js["vm"].is_null());
    assert!(p_js["js"]["code"].is_string());

    let bg_vm = json(&wasm.submit_bg_with_engine("task { Ask.ask () }", "vm"));
    assert_eq!(bg_vm["ok"], true, "{bg_vm}");
    assert!(bg_vm["vm"]["memory_ir_cbor_b64"].is_string());
    assert!(bg_vm["js"].is_null());

    let bad = json(&wasm.submit_with_engine("1 + 1", "wasm"));
    assert_eq!(bad["ok"], false);
    assert_eq!(bad["diagnostics"][0]["code"], "FLICK-P013");
}

#[test]
fn format_repl_value_manual_wire_parser_supports_all_variants_and_key_orders() {
    let cases = [
        r#"{"kind":"unit"}"#,
        r#"{"value":true,"kind":"bool"}"#,
        r#"{"text":"42","kind":"number"}"#,
        r#"{"value":"hi","kind":"string"}"#,
        r#"{"items":[{"kind":"number","text":"1"}],"kind":"list"}"#,
        r#"{"kind":"list","items":[{"kind":"number","text":"1"}],"truncated":2}"#,
        r#"{"kind":"tuple","items":[{"kind":"bool","value":false},{"kind":"unit"}]}"#,
        r#"{"fields":[["a",{"kind":"number","text":"7"}]],"kind":"record","extra":1}"#,
        r#"{"kind":"constructor","name":"Some","fields":[{"kind":"string","value":"ok"}]}"#,
        r#"{"kind":"function"}"#,
        r#"{"kind":"task"}"#,
        r#"{"kind":"ref","inner":{"kind":"number","text":"9"}}"#,
        r#"{"type_name":"OpaqueThing","kind":"opaque"}"#,
        r#"{"text":"shown!","kind":"shown"}"#,
        r#"{"kind":"cycle"}"#,
        r#"{"kind":"ellipsis"}"#,
    ];
    for raw in cases {
        let out =
            format_repl_value_inner(raw, None, Some(80)).unwrap_or_else(|e| panic!("{raw}: {e}"));
        assert!(!out.is_empty(), "{raw}");
    }
    // Escaped strings, unicode, empty collections, and deep nesting (within serde_json limit).
    let escaped = format_repl_value_inner(
        r#"{"kind":"string","value":"\"\\\n\t\r\u0000😀"}"#,
        Some("String"),
        Some(80),
    )
    .expect("escaped string");
    assert!(escaped.contains("😀"), "{escaped}");

    let mut nested = r#"{"kind":"number","text":"1"}"#.to_owned();
    for _ in 0..40 {
        nested = format!(r#"{{"kind":"ref","inner":{nested}}}"#);
    }
    assert!(format_repl_value_inner(&nested, None, Some(80)).is_ok());
    // Very deep nesting fails cleanly without stack overflow.
    let mut too_deep = r#"{"kind":"unit"}"#.to_owned();
    for _ in 0..200 {
        too_deep = format!(r#"{{"kind":"ref","inner":{too_deep}}}"#);
    }
    assert!(format_repl_value_inner(&too_deep, None, None).is_err());

    for invalid in [
        r#"{"kind":"nope"}"#,
        r#"{"kind":"bool"}"#,
        r#"{"kind":"bool","value":"not_bool"}"#,
        r#"{"kind":"number"}"#,
        r#"{"kind":"string"}"#,
        r#"{"kind":"list"}"#,
        r#"{"kind":"list","items":[],"truncated":-1}"#,
        r#"{"kind":"list","items":[],"truncated":"1"}"#,
        r#"{"kind":"tuple"}"#,
        r#"{"kind":"record"}"#,
        r#"{"kind":"record","fields":[[123,{"kind":"unit"}]]}"#,
        r#"{"kind":"record","fields":[["only_key"]]}"#,
        r#"{"kind":"constructor","name":"Some"}"#,
        r#"{"kind":"constructor","fields":[]}"#,
        r#"{"kind":"ref"}"#,
        r#"{"kind":"opaque"}"#,
        r#"{"kind":"shown"}"#,
        "123",
    ] {
        assert!(
            format_repl_value_inner(invalid, None, None).is_err(),
            "expected Err for {invalid}"
        );
    }
}
