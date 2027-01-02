use super::*;

#[test]
fn unfinished_match_arm_keeps_the_wildcard_and_offers_a_local_fix() {
    let source = r#"module App.Main exposing (classify)

fallback : String
let fallback = "other"

classify : String -> String
let classify ch =
  match ch with
  | " " -> "space"
  | "0" | "1" /* 𝄞 */ -> "digit"
    // still editing

  | _ -> fallback
"#;
    let dir = project(
        "lsp_unfinished_arm",
        &[("flick.toml", LIB), ("src/App/Main.fl", source)],
    );
    let file = uri(&dir.join("src/App/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &file, source);
    assert!(lsp.diagnostics(&file).is_empty());
    let change = |lsp: &mut Lsp, version: u32, text: &str| {
        lsp.notify(
            "textDocument/didChange",
            &json!({
                "textDocument": { "uri": file, "version": version },
                "contentChanges": [{ "text": text }]
            }),
        );
        lsp.diagnostics(&file)
    };
    for (version, body, code, insertion) in [
        (2, "", "FLICK-S007", " todo"),
        (4, "\n    let _n = \"𝄞\"", "FLICK-T019", "\n    todo"),
    ] {
        let text = source.replace(" \"digit\"", body);
        let diagnostics = change(&mut lsp, version, &text);
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        assert_eq!(diagnostics[0]["code"], code, "{diagnostics:?}");
        let end = text.find("\n    //").expect("end of unfinished arm");
        let fixes_at = |lsp: &mut Lsp, cursor: Value| {
            let reply = lsp.request(
                "textDocument/codeAction",
                &json!({
                    "textDocument": { "uri": file }, "range": { "start": cursor, "end": cursor },
                    "context": { "diagnostics": [], "only": ["quickfix"] }
                }),
            );
            reply["result"]
                .as_array()
                .expect("actions")
                .iter()
                .filter(|a| a["kind"] == "quickfix" && a["diagnostics"][0]["code"] == code)
                .cloned()
                .collect::<Vec<_>>()
        };
        let cursor = position(&text, end);
        let fixes = fixes_at(&mut lsp, cursor.clone());
        assert_eq!(fixes.len(), 1, "{code}: {fixes:?}");
        assert_eq!(fixes_at(&mut lsp, at(&text, "\n\n  | _")), fixes);
        assert!(fixes_at(&mut lsp, at(&text, "| _")).is_empty());
        let fix = &fixes[0];
        assert_eq!(fix["isPreferred"], false);
        let edited = apply_action(&text, &file, fix);
        let mut expected = text;
        expected.insert_str(end, insertion);
        assert_eq!(edited, expected);
        let after = change(&mut lsp, version + 1, &edited);
        assert_eq!(after.len(), 1, "{after:?}");
        assert_eq!(after[0]["code"], "FLICK-T022", "{after:?}");
        assert!(fixes_at(&mut lsp, cursor).is_empty());
    }
    lsp.notify(
        "textDocument/didClose",
        &json!({ "textDocument": { "uri": file } }),
    );
    lsp.close();
}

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
    let unreachable = diagnostics
        .iter()
        .find(|d| d["code"] == "FLICK-T010")
        .expect("unreachable arm");
    let first = source.find("A ->").expect("covering arm");
    let related = &unreachable["relatedInformation"][0]["location"];
    assert_eq!(related["uri"], file);
    assert_eq!(
        related["range"],
        json!({
            "start": position(source, first),
            "end": position(source, first + 1)
        })
    );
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

#[test]
fn match_on_nonempty_from_list_evaluates_the_call_once() {
    let source = "module App.Main exposing (..)\n\nimport NonEmpty\n\nkeep : List Int -> Int\nlet keep xs =\n  NonEmpty.from_list xs\n";
    let dir = project(
        "lsp_match_on_call",
        &[("flick.toml", LIB), ("src/App/Main.fl", source)],
    );
    let file = uri(&dir.join("src/App/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &file, source);
    let cursor = position(source, source.find("from_list").expect("callee"));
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
        .find(|a| a["title"] == "pattern match on `NonEmpty.from_list xs`")
        .unwrap_or_else(|| panic!("{reply}"));
    let fixed = apply_action(source, &file, action);
    assert_eq!(fixed.matches("NonEmpty.from_list xs").count(), 1);
    assert!(
        fixed.contains("  match NonEmpty.from_list xs with\n"),
        "{fixed}"
    );
    for arm in ["| None -> todo", "| Some _ -> todo"] {
        assert!(fixed.contains(arm), "{fixed}");
    }
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": file, "version": 2 }, "contentChanges": [{ "text": fixed }]
        }),
    );
    let after = lsp.diagnostics(&file);
    assert_eq!(
        after.iter().map(|d| &d["code"]).collect::<Vec<_>>(),
        ["FLICK-T022", "FLICK-T022"],
        "{after:?}"
    );
    lsp.close();
}

#[test]
fn collapse_nested_match_in_an_unsaved_buffer() {
    let source = "module App.Main exposing (..)\n\nview : Option (Option Int) -> String\nlet view state =\n  match state with\n  | None -> \"𝄞\"\n  | Some item -> \"present\"\n";
    let dir = project(
        "lsp_collapse_match",
        &[("flick.toml", LIB), ("src/App/Main.fl", source)],
    );
    let file = uri(&dir.join("src/App/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &file, source);
    let _ = lsp.diagnostics(&file);
    let nested = source.replace(
        " \"present\"",
        "\n    match item with\n    | None -> \"empty\"\n    | Some _ -> \"present\"",
    );
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": file, "version": 2 },
            "contentChanges": [{ "text": nested }]
        }),
    );
    assert!(lsp.diagnostics(&file).is_empty());
    let cursor = position(&nested, nested.find("match item").expect("inner match"));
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
        .find(|a| a["title"] == "Collapse nested match")
        .unwrap_or_else(|| panic!("{reply}"));
    assert_eq!(action["kind"], "refactor.rewrite");
    let fixed = apply_action(&nested, &file, action);
    assert_eq!(
        fixed,
        source.replace(
            "Some item ->",
            "Some None -> \"empty\"\n  | Some (Some _) ->"
        )
    );
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": file, "version": 3 },
            "contentChanges": [{ "text": fixed }]
        }),
    );
    assert!(lsp.diagnostics(&file).is_empty());
    lsp.close();
}
