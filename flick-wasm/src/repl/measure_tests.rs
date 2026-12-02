use serde_json::Value;

use super::ReplSession;

fn json(text: &str) -> Value {
    serde_json::from_str(text).expect("valid JSON")
}

#[test]
fn compile_measure_search_list_scope_and_view_ir_do_not_mutate_session() {
    let mut wasm = ReplSession::new();
    assert_eq!(json(&wasm.submit("let test = 10 - 10"))["ok"], true);
    let count_before = wasm.phrase_count();

    // `:alloc` / `:time` compilation succeeds for expressions and rolls back `it`.
    let measured = json(&wasm.compile_measure("test"));
    assert_eq!(measured["ok"], true, "{measured}");
    assert_eq!(measured["phrase"]["display_type"], "Int");
    assert_eq!(measured["vm"]["entry"]["name"], "it");
    assert!(
        measured["vm"]["memory_ir_cbor_b64"]
            .as_str()
            .is_some_and(|s| !s.is_empty()),
        "{measured}"
    );
    assert!(
        measured["js"]["code"]
            .as_str()
            .is_some_and(|s| !s.is_empty()),
        "{measured}"
    );
    assert_eq!(wasm.phrase_count(), count_before);
    assert_eq!(json(&wasm.type_of("it"))["ok"], false);

    // Declarations and `let!` are rejected cleanly without mutating the session.
    let decl_err = json(&wasm.compile_measure("let nope = 1"));
    assert_eq!(decl_err["ok"], false, "{decl_err}");
    assert!(
        decl_err["message"]
            .as_str()
            .is_some_and(|m| m.contains("expression")),
        "{decl_err}"
    );
    assert_eq!(wasm.phrase_count(), count_before);
    assert_eq!(json(&wasm.type_of("nope"))["ok"], false);

    let lb_err = json(&wasm.compile_measure("let! nope2 = 1"));
    assert_eq!(lb_err["ok"], false, "{lb_err}");
    assert_eq!(wasm.phrase_count(), count_before);

    // `:ls`, `:search`, and `:ir` inspect without mutating session state.
    let ls = json(&wasm.list_scope("test"));
    assert_eq!(ls["ok"], true, "{ls}");
    assert!(
        ls["text"].as_str().is_some_and(|t| t.contains("test")),
        "{ls}"
    );

    let search = json(&wasm.search("Int -> Int", false));
    assert_eq!(search["ok"], true, "{search}");
    assert!(
        search["text"].as_str().is_some_and(|t| !t.is_empty()),
        "{search}"
    );

    let ir = json(&wasm.view_ir("test + 1", false, false));
    assert_eq!(ir["ok"], true, "{ir}");
    assert!(
        ir["text"]
            .as_str()
            .is_some_and(|t| t.contains("session code")),
        "{ir}"
    );
    assert_eq!(wasm.phrase_count(), count_before);
    assert_eq!(json(&wasm.type_of("it"))["ok"], false);
}
