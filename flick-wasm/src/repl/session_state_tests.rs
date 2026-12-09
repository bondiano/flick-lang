use serde_json::Value;

use super::ReplSession;

fn json(text: &str) -> Value {
    serde_json::from_str(text).expect("valid JSON")
}

#[test]
fn repl_meta_round_trip_and_lost_binding_policy_enforce_rerun_hint() {
    let mut orig = ReplSession::new();
    // `Ref` is a module of `std` that its prelude does not bring
    assert_eq!(json(&orig.submit("import Ref"))["ok"], true);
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
    assert_eq!(imported["phrases"].as_array().map(Vec::len), Some(3));
    assert_eq!(json(&restored.type_of("inc"))["text"], "Int -> Int");
    assert_eq!(json(&restored.type_of("c"))["text"], "Ref Int");
    assert_eq!(
        restored.phrase_source(3).as_deref(),
        Some("let! c = Ref.make 0")
    );

    // Simulate #1016 reload fallback when no VM image can be loaded:
    let mut fallback = ReplSession::new();
    let replay_import = json(&fallback.submit_replay_declaration(1, "import Ref"));
    assert_eq!(replay_import["ok"], true, "{replay_import}");
    let replay_ok = json(&fallback.submit_replay_declaration(2, "let inc x = x + 1"));
    assert_eq!(replay_ok["ok"], true);
    let lost = json(&fallback.enter_lost_let_bang(
        3,
        "let! c = Ref.make 0",
        r#"["c"]"#,
        "compiler build changed",
    ));
    assert_eq!(lost["ok"], true);
    assert_eq!(lost["binders"], serde_json::json!(["c"]));
    assert_eq!(fallback.lost_binding_names(), r#"["c"]"#);

    // `:t c` remains available while runtime evaluation fails with `:rerun 3`.
    assert_eq!(json(&fallback.type_of("c"))["text"], "Ref Int");
    let use_lost = json(&fallback.submit("Ref.get c"));
    assert_eq!(use_lost["ok"], false, "{use_lost}");
    let diag_msg = use_lost["diagnostics"][0]["message"]
        .as_str()
        .unwrap_or_default();
    assert!(
        diag_msg.contains("was lost") && diag_msg.contains(":rerun 3"),
        "expected lost-binding diagnostic naming :rerun 3, got: {diag_msg}"
    );

    // Tainted declaration depending on `c` keeps its type without failing replay.
    let tainted = json(&fallback.submit_replay_declaration(4, "let read_c () = Ref.get c"));
    assert_eq!(tainted["ok"], true);
    assert_eq!(tainted["tainted_lost"], true);
    assert_eq!(json(&fallback.type_of("read_c"))["ok"], true);

    // Replay declaration with explicit engine mode.
    let replay_vm = json(&fallback.submit_replay_declaration_with_engine(5, "let two = 2", "vm"));
    assert_eq!(replay_vm["ok"], true);
    assert!(replay_vm["vm"]["memory_ir_cbor_b64"].is_string());
    assert!(replay_vm["js"].is_null());
    let replay_js = json(&fallback.submit_replay_declaration_with_engine(6, "let three = 3", "js"));
    assert_eq!(replay_js["ok"], true);
    assert!(replay_js["vm"].is_null());
    assert!(replay_js["js"]["code"].is_string());
}

#[test]
fn check_uses_lost_binding_reports_deterministic_first_lost_binding() {
    // Across distinct phrase modules, `(module, name)` sort picks `Repl.P2` before `Repl.P3`.
    let mut first_cross: Option<String> = None;
    for _ in 0..15 {
        let mut s = ReplSession::new();
        assert_eq!(json(&s.submit("import Ref"))["ok"], true);
        assert_eq!(
            json(&s.enter_lost_let_bang(
                2,
                "let! z_lost = Ref.make 0",
                r#"["z_lost"]"#,
                "restarted"
            ))["ok"],
            true
        );
        assert_eq!(
            json(&s.enter_lost_let_bang(
                3,
                "let! a_lost = Ref.make 1",
                r#"["a_lost"]"#,
                "restarted"
            ))["ok"],
            true
        );
        let err = json(&s.submit("(Ref.get z_lost) + (Ref.get a_lost)"));
        assert_eq!(err["ok"], false, "{err}");
        let msg = err["diagnostics"][0]["message"]
            .as_str()
            .expect("lost binding message")
            .to_owned();
        assert!(
            msg.contains("z_lost"),
            "expected Repl.P2 `z_lost` before Repl.P3 `a_lost`, got: {msg}"
        );
        if let Some(prev) = &first_cross {
            assert_eq!(&msg, prev);
        } else {
            first_cross = Some(msg);
        }
    }

    // Within a single phrase module, `(module, name)` sort picks `a_lost` before `z_lost`.
    let mut first_same: Option<String> = None;
    for _ in 0..15 {
        let mut s = ReplSession::new();
        assert_eq!(json(&s.submit("import Ref"))["ok"], true);
        assert_eq!(
            json(&s.enter_lost_let_bang(
                2,
                "let! (z_lost, a_lost) = (Ref.make 0, Ref.make 1)",
                r#"["z_lost", "a_lost"]"#,
                "restarted",
            ))["ok"],
            true
        );
        let err = json(&s.submit("(Ref.get z_lost) + (Ref.get a_lost)"));
        assert_eq!(err["ok"], false, "{err}");
        let msg = err["diagnostics"][0]["message"]
            .as_str()
            .expect("lost binding message")
            .to_owned();
        assert!(
            msg.contains("a_lost"),
            "expected sorted earliest lost binding `a_lost`, got: {msg}"
        );
        if let Some(prev) = &first_same {
            assert_eq!(&msg, prev);
        } else {
            first_same = Some(msg);
        }
    }
}
