use std::fs::read_to_string;
use std::path::Path;

use serde_json::Value;

use crate::Session;

use super::json;

#[test]
#[allow(clippy::too_many_lines)]
fn type_let_hover_budget_helper_edit_and_utf16_definition_in_wasm_session() {
    let fixture_path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/check/pass/types/ide_type_queries.fl");
    let source = read_to_string(fixture_path).expect("checked-in IDE fixture");
    let mut session = Session::new();
    assert_eq!(json(&session.update(&source)), Value::Array(Vec::new()));

    let utf16_at = |text: &str, needle: &str, within: &str| -> u32 {
        let byte = text.find(needle).expect(needle) + needle.find(within).expect(within);
        crate::utf16_offset(text, u32::try_from(byte).expect("u32"))
    };

    // 1. `WithoutMissing {; Missing, Timeout}` -> signature + `{; Timeout}`, and local `definition`.
    let wm_at = utf16_at(
        &source,
        "WithoutMissing {; Missing, Timeout}",
        "WithoutMissing",
    );
    let wm_hover = json(&session.hover(wm_at + 2));
    assert_eq!(wm_hover["from"], wm_at);
    assert_eq!(
        wm_hover["to"],
        wm_at + u32::try_from("WithoutMissing".len()).expect("u32")
    );
    let wm_text = wm_hover["text"].as_str().expect("hover text");
    assert!(
        wm_text.contains("type let WithoutMissing e = {; -Missing | e}")
            && wm_text.contains("WithoutMissing {; Missing, Timeout} = {; Timeout}"),
        "{wm_text}"
    );

    let wm_def = json(&session.definition(wm_at + 2));
    let wm_decl_at = utf16_at(&source, "type let WithoutMissing", "WithoutMissing");
    assert_eq!(wm_def["kind"], "local");
    assert_eq!(wm_def["from"], wm_decl_at);
    assert_eq!(
        wm_def["to"],
        wm_decl_at + u32::try_from("WithoutMissing".len()).expect("u32")
    );

    // 2. `ElemOrSelf t` reports blocked scrutinee `t`.
    let blocked_at = utf16_at(&source, "generic : ElemOrSelf t", "ElemOrSelf");
    let blocked_hover = json(&session.hover(blocked_at + 2));
    assert!(
        blocked_hover["text"]
            .as_str()
            .is_some_and(|t| t.contains("ElemOrSelf t  -- blocked on `t`")),
        "{blocked_hover}"
    );

    // 3. `Spin 20000` exhausts default interactive budget, and computes `0` with `hover_with_budget`.
    let spin_at = utf16_at(&source, "Spin 20000", "Spin");
    let spin_default = json(&session.hover(spin_at + 1));
    assert!(
        spin_default["text"]
            .as_str()
            .is_some_and(|t| t.contains("exceeded interactive budget")),
        "{spin_default}"
    );
    let spin_large = json(&session.hover_with_budget(spin_at + 1, 50_000));
    assert!(
        spin_large["text"]
            .as_str()
            .is_some_and(|t| t.contains("Spin 20000 = 0")),
        "{spin_large}"
    );

    // 4. Builtin stdlib `definition` preview (`Platform.stdout_line`) and UTF-16 range after `🚀`.
    let stdout_at = utf16_at(&source, "Platform.stdout_line", "stdout_line");
    let stdout_def = json(&session.definition(stdout_at + 2));
    assert_eq!(stdout_def["kind"], "builtin");
    assert_eq!(stdout_def["module"], "Platform");
    assert!(
        stdout_def["preview"]
            .as_str()
            .is_some_and(|p| p.contains("stdout_line")),
        "{stdout_def}"
    );

    let show_at = utf16_at(&source, "Platform.stdout_line (\"🚀 \" ++ show b)", "show");
    let show_hover = json(&session.hover(show_at + 1));
    assert_eq!(show_hover["from"], show_at);
    assert_eq!(show_hover["to"], show_at + 4);

    // 5. Private helper body edit with unchanged public kind updates subsequent hover on `Public 5`.
    let pub_at = utf16_at(&source, "Public 5", "Public");
    assert!(
        json(&session.hover(pub_at + 1))["text"]
            .as_str()
            .is_some_and(|t| t.contains("Public 5 = 6"))
    );
    let edited = source.replace("type let Helper n = n + 1", "type let Helper n = n + 20");
    assert_eq!(json(&session.update(&edited)), Value::Array(Vec::new()));
    let pub_after = json(&session.hover(pub_at + 1));
    assert!(
        pub_after["text"]
            .as_str()
            .is_some_and(|t| t.contains("Public 5 = 25")),
        "{pub_after}"
    );
}
