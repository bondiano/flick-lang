use serde_json::Value;

use super::ReplSession;

fn json(text: &str) -> Value {
    serde_json::from_str(text).expect("valid JSON")
}

#[test]
fn repl_meta_round_trip_and_lost_binding_policy_enforce_rerun_hint() {
    let mut orig = ReplSession::new();
    assert_eq!(json(&orig.submit("let inc x = x + 1"))["ok"], true);
    assert_eq!(json(&orig.submit("let! c = Ref.make 0"))["ok"], true);

    let ifaces_cbor = orig
        .export_phrase_interfaces()
        .expect("export phrase interfaces");
    assert!(!ifaces_cbor.is_empty());
    let meta_cbor = orig.export_repl_meta().expect("export repl meta");
    assert!(!meta_cbor.is_empty());

    let mut restored = ReplSession::new();
    let imported: Value = serde_json::from_str(
        &restored
            .import_image_meta(&meta_cbor)
            .expect("import repl meta"),
    )
    .expect("valid imported meta JSON");
    assert_eq!(imported["phrases"].as_array().map(Vec::len), Some(2));
    assert_eq!(json(&restored.type_of("inc"))["text"], "Int -> Int");
    assert_eq!(json(&restored.type_of("c"))["text"], "Ref Int");
    assert_eq!(
        restored.phrase_source(2).as_deref(),
        Some("let! c = Ref.make 0")
    );

    // Simulate #1016 reload fallback when no VM image can be loaded:
    let mut fallback = ReplSession::new();
    let replay_ok = json(&fallback.submit_replay_declaration(1, "let inc x = x + 1"));
    assert_eq!(replay_ok["ok"], true);
    let lost = json(&fallback.enter_lost_let_bang(
        2,
        "let! c = Ref.make 0",
        r#"["c"]"#,
        "compiler build changed",
    ));
    assert_eq!(lost["ok"], true);
    assert_eq!(lost["binders"], serde_json::json!(["c"]));
    assert_eq!(fallback.lost_binding_names(), r#"["c"]"#);

    // `:t c` remains available while runtime evaluation fails with `:rerun 2`.
    assert_eq!(json(&fallback.type_of("c"))["text"], "Ref Int");
    let use_lost = json(&fallback.submit("Ref.get c"));
    assert_eq!(use_lost["ok"], false, "{use_lost}");
    let diag_msg = use_lost["diagnostics"][0]["message"]
        .as_str()
        .unwrap_or_default();
    assert!(
        diag_msg.contains("was lost") && diag_msg.contains(":rerun 2"),
        "expected lost-binding diagnostic naming :rerun 2, got: {diag_msg}"
    );

    // Tainted declaration depending on `c` keeps its type without failing replay.
    let tainted = json(&fallback.submit_replay_declaration(3, "let read_c () = Ref.get c"));
    assert_eq!(tainted["ok"], true);
    assert_eq!(tainted["tainted_lost"], true);
    assert_eq!(json(&fallback.type_of("read_c"))["ok"], true);
}
