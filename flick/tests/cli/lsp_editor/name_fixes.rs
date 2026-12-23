use super::*;

/// Ask the server for actions on the first unknown name and check the
/// actual replacement on the open buffer, including any secondary edits.
fn unknown_actions(lsp: &mut Lsp, file: &str) -> Vec<Value> {
    let diagnostics = lsp.diagnostics(file);
    let unknown = diagnostics
        .iter()
        .find(|d| d["code"] == "FLICK-T001")
        .unwrap_or_else(|| panic!("expected an unknown name: {diagnostics:?}"));
    let reply = lsp.request(
        "textDocument/codeAction",
        &json!({
            "textDocument": { "uri": file }, "range": unknown["range"],
            "context": { "diagnostics": [unknown] }
        }),
    );
    reply["result"].as_array().expect("actions").clone()
}

#[test]
fn resolve_a_call_then_declare_a_missing_type_in_the_unsaved_document() {
    let source = "module App.Main exposing (keep)\n\nimport NonEmpty as NE\n\nkeep : NE.NonEmpty Int -> Int\nlet keep xs = /* 🦀 */ head xs\n";
    let dir = project(
        "lsp_name_fixes",
        &[("flick.toml", LIB), ("src/App/Main.fl", source)],
    );
    let file = uri(&dir.join("src/App/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &file, source);
    let changes = |version, text: &str| {
        json!({
            "textDocument": { "uri": file, "version": version }, "contentChanges": [{ "text": text }]
        })
    };
    let actions = unknown_actions(&mut lsp, &file);
    assert_eq!(
        actions[0]["title"], "did you mean `NE.head`?",
        "{actions:?}"
    );
    assert_eq!(actions[0]["isPreferred"], false);
    let fixed = apply_action(source, &file, &actions[0]);
    assert_eq!(fixed, source.replace("head xs", "NE.head xs"));
    lsp.notify("textDocument/didChange", &changes(2, &fixed));
    assert!(lsp.diagnostics(&file).is_empty());

    let source = "module App.Main exposing (keep)\n\ntype User = Named String\n\nkeep : Page User -> Page User\nlet keep page = page\n";
    lsp.notify("textDocument/didChange", &changes(3, source));
    let actions = unknown_actions(&mut lsp, &file);
    let define = actions
        .iter()
        .find(|a| a["title"] == "define type `Page`")
        .unwrap_or_else(|| panic!("{actions:?}"));
    assert_eq!(define["kind"], "quickfix");
    let fixed = apply_action(source, &file, define);
    assert_eq!(fixed, format!("{source}\ntype Page a\n"));
    lsp.notify("textDocument/didChange", &changes(4, &fixed));
    let after = lsp.diagnostics(&file);
    assert!(after.is_empty(), "{after:?}");
    lsp.notify(
        "textDocument/didClose",
        &json!({ "textDocument": { "uri": file } }),
    );
    lsp.close();
}

#[test]
fn ambiguous_spelling_fixes_are_separate_and_neither_is_preferred() {
    let source = "module App.Main exposing (keep)\n\nkeep : Int -> Int -> Int\nlet keep first fist = frst + first + fist\n";
    let dir = project(
        "lsp_spelling_ties",
        &[("flick.toml", LIB), ("src/App/Main.fl", source)],
    );
    let file = uri(&dir.join("src/App/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &file, source);
    let actions = unknown_actions(&mut lsp, &file);
    let replacements: Vec<_> = actions
        .iter()
        .filter(|a| {
            a["title"]
                .as_str()
                .is_some_and(|s| s.starts_with("did you mean"))
        })
        .map(|a| {
            assert_eq!(a["isPreferred"], false);
            apply_action(source, &file, a)
        })
        .collect();
    assert_eq!(
        replacements,
        [
            source.replace("frst", "first"),
            source.replace("frst", "fist")
        ]
    );
    lsp.close();
}

#[test]
fn add_missing_type_parameters_to_the_open_declaration() {
    let source = "module App.Main exposing (..)\r\n\r\ntype Box /* 🦀 */ = Box a b a\r\n";
    let dir = project(
        "lsp_type_parameters",
        &[("flick.toml", LIB), ("src/App/Main.fl", source)],
    );
    let file = uri(&dir.join("src/App/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &file, source);
    let actions = unknown_actions(&mut lsp, &file);
    let fix = actions
        .iter()
        .find(|action| {
            action["title"]
                .as_str()
                .is_some_and(|s| s.starts_with("add missing type parameters"))
        })
        .unwrap_or_else(|| panic!("{actions:?}"));
    assert_eq!(fix["kind"], "quickfix");
    assert_ne!(fix["isPreferred"], true);
    let fixed = apply_action(source, &file, fix);
    assert_eq!(fixed, source.replace("type Box", "type Box a b"));
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": file, "version": 2 },
            "contentChanges": [{ "text": fixed }]
        }),
    );
    let after = lsp.diagnostics(&file);
    assert!(after.is_empty(), "{after:?}");
    lsp.notify(
        "textDocument/didClose",
        &json!({ "textDocument": { "uri": file } }),
    );
    lsp.close();
}
