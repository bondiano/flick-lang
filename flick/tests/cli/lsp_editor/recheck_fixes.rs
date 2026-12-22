use std::ops::Range;

use super::*;

/// Drive a single quick fix through the editor. Only the open buffer changes,
/// so a stale analysis of the file on disk cannot pass the assertions.
fn recheck_fix(
    project_name: &str,
    text: &str,
    code: &str,
    selected: Range<usize>,
    count: usize,
) -> (String, Vec<Value>) {
    let dir = project(
        project_name,
        &[("flick.toml", LIB), ("src/App/Main.fl", text)],
    );
    let file = uri(&dir.join("src/App/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &file, text);
    let diagnostics = lsp.diagnostics(&file);
    assert_eq!(diagnostics.len(), count, "{diagnostics:?}");
    assert!(
        diagnostics.iter().all(|d| d["code"] == code),
        "{diagnostics:?}"
    );
    let selected = &diagnostics[selected];
    let range = json!({
        "start": selected[0]["range"]["start"],
        "end": selected.last().expect("selected diagnostic")["range"]["end"]
    });
    let reply = lsp.request(
        "textDocument/codeAction",
        &json!({
            "textDocument": { "uri": file }, "range": range,
            "context": { "diagnostics": selected, "only": ["quickfix"] }
        }),
    );
    let actions: Vec<_> = reply["result"]
        .as_array()
        .expect("actions")
        .iter()
        .filter(|a| a["kind"] == "quickfix" && a["diagnostics"][0]["code"] == code)
        .collect();
    let [fix] = actions.as_slice() else {
        panic!("expected one quick fix for {selected:?}: {reply}");
    };
    assert_eq!(fix["diagnostics"], json!(selected));
    assert_eq!(fix["isPreferred"], false, "{fix}");
    let fixed = apply_action(text, &file, fix);
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": file, "version": 2 },
            "contentChanges": [{ "text": fixed }]
        }),
    );
    let after = lsp.diagnostics(&file);
    lsp.notify(
        "textDocument/didClose",
        &json!({ "textDocument": { "uri": file } }),
    );
    lsp.close();
    (fixed, after)
}

#[test]
fn r013_from_either_alternative_rechecks_without_a_binding_error() {
    let text = r#"module App.Main exposing (..)

type State = A Int | B Int

view : State -> String
let view state =
  match state with
  | A x | /* 𝄞 */ B x -> "ok"
"#;
    let expected = text.replace("A x", "A _x").replace("B x", "B _x");
    for selected in [0..1, 1..2, 0..2] {
        let (fixed, after) = recheck_fix("lsp_or_pattern_fix", text, "FLICK-R013", selected, 2);
        assert!(after.is_empty(), "{fixed}\n{after:?}");
        assert_eq!(fixed, expected);
    }
}

#[test]
fn t009_rechecks_with_only_the_nine_new_todo_warnings() {
    let text = "module App.Main exposing (..)

type State = A | B | C | D | E | F | G | H | I | J

view : State -> Int
let view state =
  match state with
  | A -> 1 // 𝄞
";
    let (fixed, after) = recheck_fix("lsp_missing_arms_fix", text, "FLICK-T009", 0..1, 1);
    assert!(
        after
            .iter()
            .all(|d| d["code"] == "FLICK-T022" && d["severity"] == 2),
        "{fixed}\n{after:?}"
    );
    assert_eq!(after.len(), 9);
    let mut expected = text.to_owned();
    for variant in 'B'..='J' {
        writeln!(expected, "  | {variant} -> todo").expect("write string");
    }
    assert_eq!(fixed, expected);
}

#[test]
fn inserting_a_record_separator_clears_the_parse_error_without_cascades() {
    for decl in [
        "type alias User = { name : String email : String }",
        "user : { name : String; email : String }\nlet user = { name = \"𝄞\" email = \"a@b\" }",
    ] {
        let text = format!("module App.Main exposing (..)\n\n{decl}\n");
        let (fixed, after) = recheck_fix("lsp_record_separator", &text, "FLICK-S007", 0..1, 1);
        assert!(after.is_empty(), "{fixed}\n{after:?}");
        let mut expected = text.clone();
        expected.insert(text.rfind(" email").expect("second field"), ';');
        assert_eq!(fixed, expected);
    }
}

#[test]
fn t023_removes_only_the_bare_echo_stage() {
    let text = "module App.Main exposing (..)\n\nrender : Int -> String\nlet render n =\n  n\n  |> echo\n  |> show\n";
    let (fixed, after) = recheck_fix("lsp_echo_stage", text, "FLICK-T023", 0..1, 1);
    assert_eq!(fixed, text.replace("  |> echo\n", ""));
    assert!(after.is_empty(), "{fixed}\n{after:?}");
}
