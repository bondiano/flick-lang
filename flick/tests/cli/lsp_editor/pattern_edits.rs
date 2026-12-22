use super::*;

#[test]
fn edit_patterns_consecutively_in_the_unsaved_document() {
    let source = r#"module App.Main exposing (..)

type State = A | B | C

view : State -> String
let view state =
  match state with
  | A -> "𝄞"
  | A -> "never"
  | _ -> "rest"
"#;
    let dir = project(
        "lsp_pattern_edits",
        &[("flick.toml", LIB), ("src/App/Main.fl", source)],
    );
    let file = uri(&dir.join("src/App/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &file, source);
    let diagnostics = lsp.diagnostics(&file);
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    assert!(diagnostics.iter().any(|d| d["code"] == "FLICK-T010"));
    assert!(diagnostics.iter().any(|d| d["code"] == "FLICK-T055"));

    let cleaned = source.replace("  | A -> \"never\"\n", "");
    let expanded = cleaned.replace("| _", "| B | C");
    let split = expanded.replace("| B | C ->", "| B -> \"rest\"\n  | C ->");
    let mut text = source.to_owned();
    for (version, (needle, title, expected)) in [
        ("A -> \"never\"", "remove unreachable arm", &cleaned),
        ("_ ->", "expand wildcard pattern", &expanded),
        ("B | C ->", "Split match arm", &split),
        ("C ->", "Merge match arms", &expanded),
    ]
    .into_iter()
    .enumerate()
    {
        let cursor = position(&text, text.find(needle).expect("pattern"));
        let reply = lsp.request(
            "textDocument/codeAction",
            &json!({
                "textDocument": { "uri": file }, "range": { "start": cursor, "end": cursor },
                "context": { "diagnostics": [] }
            }),
        );
        let action = reply["result"]
            .as_array()
            .expect("actions")
            .iter()
            .find(|a| a["title"] == title)
            .unwrap_or_else(|| panic!("{title}: {reply}"));
        text = apply_action(&text, &file, action);
        assert_eq!(&text, expected);
        lsp.notify(
            "textDocument/didChange",
            &json!({
                "textDocument": { "uri": file, "version": version + 2 },
                "contentChanges": [{ "text": text }]
            }),
        );
        let after = lsp.diagnostics(&file);
        if version == 0 {
            // The final wildcard still covers B and C until the next edit.
            assert_eq!(after.len(), 1, "{after:?}");
            assert_eq!(after[0]["code"], "FLICK-T055");
        } else {
            assert!(after.is_empty(), "{title}\n{text}\n{after:?}");
        }
    }
    lsp.close();
}
