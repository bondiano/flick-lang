use super::*;

const DOUBLED: &str = "module App.Main exposing (..)

import List

doubled : List Int -> List Int
let doubled xs = List.map (fun x -> x * 2) xs
";

/// The LSP position of the byte offset `at` in ASCII text.
fn position(text: &str, at: usize) -> Value {
    let line = text[..at].matches('\n').count();
    let character = at - text[..at].rfind('\n').map_or(0, |i| i + 1);
    json!({ "line": line, "character": character })
}

/// The byte offset of an LSP position in ASCII text.
fn offset(text: &str, position: &Value) -> usize {
    let line = usize::try_from(position["line"].as_u64().expect("line")).expect("small");
    let character =
        usize::try_from(position["character"].as_u64().expect("character")).expect("small");
    text.split_inclusive('\n')
        .take(line)
        .map(str::len)
        .sum::<usize>()
        + character
}

/// `text` with the first edit of `action` to `file` made.
fn applied(text: &str, action: &Value, file: &Path) -> String {
    let edit = &action["edit"]["changes"][uri(file)][0];
    let mut out = text.to_owned();
    let (start, end) = (
        offset(text, &edit["range"]["start"]),
        offset(text, &edit["range"]["end"]),
    );
    out.replace_range(start..end, edit["newText"].as_str().expect("replacement"));
    out
}

#[test]
fn the_shortening_quick_fix_is_the_cli_fix_and_the_section_expands_back() {
    let dir = project(
        "lsp_section_actions",
        &[("flick.toml", LIB), ("src/App/Main.fl", DOUBLED)],
    );
    let file = dir.join("src/App/Main.fl");
    let document = json!({ "uri": uri(&file) });
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": DOUBLED } }));
    let diagnostics = lsp.diagnostics(&uri(&file));
    let diagnostic = diagnostics
        .iter()
        .find(|d| d["code"] == "FLICK-T097")
        .unwrap_or_else(|| panic!("a T097 report: {diagnostics:?}"));
    let actions = lsp.request(
        "textDocument/codeAction",
        &json!({ "textDocument": document, "range": diagnostic["range"], "context": { "diagnostics": [diagnostic] } }),
    );
    let quick = (actions["result"].as_array().expect("actions").iter())
        .find(|a| a["title"] == "write `(* 2)`")
        .unwrap_or_else(|| panic!("the shortening: {actions:?}"));
    assert_eq!(quick["kind"], "quickfix");
    assert_eq!(quick["isPreferred"], true);
    let shortened = applied(DOUBLED, quick, &file);
    // the editor's fix is the one `flick check --fix` makes
    let fixed = flick_in(&dir, &["check", "--fix"]);
    assert!(fixed.status.success(), "{fixed:?}");
    let on_disk = fs::read_to_string(&file).expect("read");
    assert_eq!(shortened, on_disk);
    assert!(on_disk.contains("List.map (* 2) xs"), "{on_disk}");

    // the section expands back into the function, on request only
    lsp.notify("textDocument/didChange", &json!({ "textDocument": { "uri": uri(&file), "version": 2 }, "contentChanges": [{ "text": on_disk }] }));
    let at = position(&on_disk, on_disk.find("(* 2)").expect("the section") + 1);
    let actions = lsp.request(
        "textDocument/codeAction",
        &json!({ "textDocument": document, "range": { "start": at, "end": at }, "context": { "diagnostics": [] } }),
    );
    let expand = (actions["result"].as_array().expect("actions").iter())
        .find(|a| a["title"] == "write `(* 2)` as a function")
        .unwrap_or_else(|| panic!("the expansion: {actions:?}"));
    assert_eq!(expand["kind"], "refactor.rewrite");
    assert_ne!(expand["isPreferred"], true);
    let expanded = applied(&on_disk, expand, &file);
    assert!(
        expanded.contains("List.map (fun x -> x * 2) xs"),
        "{expanded}"
    );
}

const AREAS: &str = "module App.Main exposing (..)

import List

type alias Box = { width : Int; height : Int }

areas : List Box -> List Int
let areas boxes = List.map (_1.width * _1.height) boxes
";

#[test]
fn a_placeholder_hovers_finds_its_uses_and_refuses_a_rename() {
    let dir = project(
        "lsp_section_placeholders",
        &[("flick.toml", LIB), ("src/App/Main.fl", AREAS)],
    );
    let file = dir.join("src/App/Main.fl");
    let document = json!({ "uri": uri(&file) });
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": AREAS } }));
    assert!(lsp.diagnostics(&uri(&file)).is_empty());
    let at = position(AREAS, AREAS.find("_1.height").expect("a placeholder"));
    let hover = lsp.request(
        "textDocument/hover",
        &json!({ "textDocument": document, "position": at }),
    );
    let markdown = hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(
        markdown.contains("the parameter of")
            && markdown.contains("// fun x -> x.width * x.height"),
        "{hover}"
    );
    let references = lsp.request(
        "textDocument/references",
        &json!({ "textDocument": document, "position": at, "context": { "includeDeclaration": true } }),
    );
    let found = references["result"].as_array().expect("references");
    assert_eq!(found.len(), 2, "{references}");
    let refused = lsp.request(
        "textDocument/prepareRename",
        &json!({ "textDocument": document, "position": at }),
    );
    assert!(
        refused["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("write its section as a function")),
        "{refused}"
    );
}
