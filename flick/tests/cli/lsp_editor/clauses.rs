use super::*;

const SOURCE: &str = r#"module App.Main exposing (render)

render : Option String -> String
let render item = "𝄞" ++ (fun value ->
  match value with
  | Some name when name == "" -> "blank"
  | Some name -> name
  | None -> "empty"
) item
"#;

#[test]
fn match_to_function_clauses_uses_the_open_buffer_and_utf16_edits() {
    let saved = SOURCE.replace("match value with", "let saved = value\n  match saved with");
    let dir = project(
        "lsp_match_to_clauses",
        &[("flick.toml", LIB), ("src/App/Main.fl", &saved)],
    );
    let file = uri(&dir.join("src/App/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    lsp.notify(
        "textDocument/didOpen",
        &json!({ "textDocument": {
        "uri": file, "languageId": "flick", "version": 1, "text": saved
    } }),
    );
    let action_at = |lsp: &mut Lsp, text: &str, needle| {
        let cursor = at(text, needle);
        let reply = lsp.request(
            "textDocument/codeAction",
            &json!({
                "textDocument": { "uri": file }, "range": { "start": cursor, "end": cursor },
                "context": { "diagnostics": [], "only": ["refactor.rewrite"] }
            }),
        );
        reply["result"]
            .as_array()
            .expect("actions")
            .iter()
            .find(|a| a["title"] == "Convert match to function clauses")
            .cloned()
    };
    assert!(action_at(&mut lsp, &saved, "match saved").is_none());
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": file, "version": 2 }, "contentChanges": [{ "text": SOURCE }]
        }),
    );
    let action = action_at(&mut lsp, SOURCE, "fun value").expect("clause refactor");
    assert_eq!(action["kind"], "refactor.rewrite");
    let mut edits: Vec<_> = action["edit"]["changes"][&file]
        .as_array()
        .expect("edits")
        .iter()
        .map(|edit| {
            let range = &edit["range"];
            (
                byte_offset(SOURCE, &range["start"]),
                byte_offset(SOURCE, &range["end"]),
                edit["newText"].as_str().expect("replacement"),
            )
        })
        .collect();
    edits.sort_by_key(|&(start, _, _)| start);
    let mut rewritten = SOURCE.to_owned();
    for (start, end, replacement) in edits.into_iter().rev() {
        rewritten.replace_range(start..end, replacement);
    }
    assert!(rewritten.contains(r#""𝄞" ++ (fun"#), "{rewritten}");
    assert!(
        rewritten.contains(r#"| Some name when name == "" -> "blank""#),
        "{rewritten}"
    );
    assert!(!rewritten.contains("match value"), "{rewritten}");
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": file, "version": 3 }, "contentChanges": [{ "text": rewritten }]
        }),
    );
    assert!(action_at(&mut lsp, &rewritten, "fun").is_none());
    fs::write(dir.join("src/App/Main.fl"), rewritten).expect("save the workspace edit");
    lsp.notify(
        "textDocument/didClose",
        &json!({ "textDocument": { "uri": file } }),
    );
    lsp.close();
    let check = flick_in(&dir, &["check", "--warnings-as-errors"]);
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
}
