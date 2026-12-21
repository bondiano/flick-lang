use serde_json::{Value, json};

use super::ReplSession;

const PRICE: &str = "module Scratch exposing (price)\n\nprice : Int -> Int\nlet price x = x * 2\n";

fn json(text: &str) -> Value {
    serde_json::from_str(text).expect("valid JSON")
}

fn watches(wasm: &mut ReplSession, exprs: &[&str]) -> Value {
    json(&wasm.prepare_watches(&json!(exprs).to_string()))
}

#[test]
fn a_save_that_checks_is_the_revision_watches_and_phrases_see() {
    let mut wasm = ReplSession::new();
    let saved = json(&wasm.save_source(PRICE));
    assert_eq!(saved["ok"], true, "{saved}");
    assert_eq!(saved["revision"], 1);
    assert_eq!(saved["module"], "Scratch");
    assert_eq!(json(&wasm.submit("import Scratch"))["ok"], true);
    let phrase = json(&wasm.submit("Scratch.price 21"));
    assert_eq!(phrase["ok"], true, "{phrase}");

    let prepared = watches(&mut wasm, &["Scratch.price 21", "Scratch.price 1 + 1"]);
    assert_eq!(prepared["revision"], 1, "{prepared}");
    let program = prepared["vm"]["memory_ir_cbor_b64"]
        .as_str()
        .unwrap_or_default();
    assert!(!program.is_empty(), "{prepared}");
    for (at, watch) in prepared["watches"]
        .as_array()
        .expect("watches")
        .iter()
        .enumerate()
    {
        assert_eq!(watch["ok"], true, "{watch}");
        assert_eq!(watch["signature"], "Int");
        assert_eq!(watch["entry"]["module"], "Repl.View");
        assert_eq!(watch["entry"]["name"], format!("__repl_watch_{at}"));
        assert!(watch["type_descriptor"].is_object(), "{watch}");
    }
}

#[test]
fn a_rejected_save_keeps_the_revision_and_its_errors_are_placed() {
    let mut wasm = ReplSession::new();
    assert_eq!(json(&wasm.save_source(PRICE))["ok"], true);
    let refused = json(&wasm.save_source(&PRICE.replace("x * 2", "x * \"two\"")));
    assert_eq!(refused["ok"], false, "{refused}");
    assert_eq!(refused["revision"], 1);
    let error = &refused["diagnostics"][0];
    assert_eq!(error["severity"], "error", "{refused}");
    assert_eq!(error["start"], json!([3, 18]), "{refused}");
    let prepared = watches(&mut wasm, &["Scratch.price 21"]);
    assert_eq!(prepared["revision"], 1);
    assert_eq!(prepared["watches"][0]["ok"], true, "{prepared}");
}

#[test]
fn what_a_watch_cannot_be_is_refused_without_the_others() {
    let mut wasm = ReplSession::new();
    assert_eq!(json(&wasm.save_source(PRICE))["ok"], true);
    assert_eq!(json(&wasm.submit("let local = 5"))["ok"], true);
    let prepared = watches(
        &mut wasm,
        &[
            "Scratch.price 2",
            "local + 1",
            "Scratch.missing",
            "task { 1 }",
        ],
    );
    let all = prepared["watches"].as_array().expect("watches");
    assert_eq!(all[0]["ok"], true, "{prepared}");
    let message = |at: usize| all[at]["message"].as_str().unwrap_or_default().to_owned();
    assert!(
        message(1).contains("a watch sees only project code"),
        "{prepared}"
    );
    assert!(message(2).contains("missing"), "{prepared}");
    assert!(
        message(3).contains("a watch must be a pure value"),
        "{prepared}"
    );
    assert!(
        prepared["vm"]["memory_ir_cbor_b64"].is_string(),
        "{prepared}"
    );
}

#[test]
fn a_save_that_breaks_a_phrase_is_refused_until_a_full_reload() {
    let mut wasm = ReplSession::new();
    assert_eq!(json(&wasm.save_source(PRICE))["ok"], true);
    assert_eq!(json(&wasm.submit("import Scratch"))["ok"], true);
    assert_eq!(
        json(&wasm.submit("let quoted = Scratch.price 21"))["ok"],
        true
    );
    let renamed = PRICE.replace("price", "cost");
    let refused = json(&wasm.save_source(&renamed));
    assert_eq!(refused["ok"], false, "{refused}");
    assert_eq!(refused["revision"], 1);
    let report = refused["incompatible"].as_str().unwrap_or_default();
    assert!(
        report.contains("let quoted = Scratch.price 21"),
        "{refused}"
    );

    // a full reload that does not check leaves the session as it was
    let broken = json(&wasm.reload_source(&renamed.replace("x * 2", "x * \"two\"")));
    assert_eq!(broken["ok"], false, "{broken}");
    assert_eq!(json(&wasm.submit("quoted"))["ok"], true);

    let reloaded = json(&wasm.reload_source(&renamed));
    assert_eq!(reloaded["ok"], true, "{reloaded}");
    assert_eq!(reloaded["revision"], 2, "{reloaded}");
    // the session starts again: its phrases are the caller's to replay
    assert_eq!(json(&wasm.submit("quoted"))["ok"], false);
    assert_eq!(json(&wasm.submit("import Scratch"))["ok"], true);
    assert_eq!(json(&wasm.submit("Scratch.cost 2"))["ok"], true);
}
