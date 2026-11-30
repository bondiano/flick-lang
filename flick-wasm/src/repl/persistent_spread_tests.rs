use super::ReplSession;

#[test]
fn generic_record_merge_resolves_across_persistent_phrases() {
    let mut session = ReplSession::new();
    for source in [
        "let merge left right = { ...left; ...right }",
        "let base = { value = 1; kept = true }",
        "let changed = merge base { value = \"right\"; extra = 4 }",
    ] {
        let output: serde_json::Value =
            serde_json::from_str(&session.submit(source)).expect("JSON");
        assert_eq!(output["ok"], true, "{source}: {output}");
    }
    for (source, expected) in [("changed.value", "String"), ("base.value", "Int")] {
        let output: serde_json::Value =
            serde_json::from_str(&session.submit(source)).expect("JSON");
        assert_eq!(output["ok"], true, "{source}: {output}");
        assert_eq!(output["phrase"]["value_type"], expected);
    }
}
