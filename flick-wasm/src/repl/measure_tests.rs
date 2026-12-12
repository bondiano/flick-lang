use serde_json::Value;

use super::ReplSession;

fn json(text: &str) -> Value {
    serde_json::from_str(text).expect("valid JSON")
}

#[test]
fn compile_measure_search_list_scope_and_view_ir_do_not_mutate_session() {
    let mut wasm = ReplSession::new();
    assert_eq!(json(&wasm.submit("import List"))["ok"], true);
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

    // compile_measure_with_engine must respect engine modes and never mutate chunk_seq / js_emitted_builtins.
    let seq_before = wasm.chunk_seq;
    let builtins_before = wasm.js_emitted_builtins.clone();
    let paths_before = wasm.js_phrase_paths.clone();

    let m_vm = json(&wasm.compile_measure_with_engine("test + 1", "vm"));
    assert_eq!(m_vm["ok"], true, "{m_vm}");
    assert!(m_vm["vm"]["memory_ir_cbor_b64"].is_string());
    assert!(m_vm["js"].is_null());
    assert!(m_vm["js_request"].is_null());

    let m_js = json(&wasm.compile_measure_with_engine("test + 2", "js"));
    assert_eq!(m_js["ok"], true, "{m_js}");
    assert!(m_js["vm"].is_null());
    assert!(m_js["js"]["code"].is_string());

    let m_js_2 = json(&wasm.compile_measure_with_engine("test + 3", "js"));
    assert_eq!(m_js_2["ok"], true, "{m_js_2}");
    assert!(m_js_2["vm"].is_null());
    assert!(m_js_2["js"]["code"].is_string());
    assert_ne!(
        m_js["js"]["path"], m_js_2["js"]["path"],
        "consecutive :time compilations must emit distinct chunk paths so linkCache never collides"
    );

    let m_both = json(&wasm.compile_measure_with_engine("List.length [1, 2]", "both"));
    assert_eq!(m_both["ok"], true, "{m_both}");
    assert!(m_both["vm"]["memory_ir_cbor_b64"].is_string());
    assert!(m_both["js"]["code"].is_string());
    assert_ne!(m_js_2["js"]["path"], m_both["js"]["path"]);

    assert_eq!(wasm.chunk_seq, seq_before);
    assert_eq!(wasm.js_emitted_builtins, builtins_before);
    assert_eq!(wasm.js_phrase_paths, paths_before);
    assert_eq!(wasm.phrase_count(), count_before);

    // Confirming JS builtins records valid module names without panicking on invalid JSON.
    wasm.confirm_js_builtins(r#"["Custom.Mod","Option"]"#);
    assert!(wasm.js_emitted_builtins.contains("Custom.Mod"));
    assert!(wasm.js_emitted_builtins.contains("Option"));
    wasm.confirm_js_builtins("not-valid-json");
    assert_eq!(wasm.js_emitted_builtins.len(), builtins_before.len() + 2);
}
