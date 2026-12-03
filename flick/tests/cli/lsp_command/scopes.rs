//! Edits beyond one document the editor previews: a section's parameters
//! swapped with its calls, the safe fixes of every workspace member, and
//! the rename of names spelled `_1` (#1629).

use std::path::Path;

use serde_json::{Value, json};

use super::{LIB, Lsp, uri};
use crate::common::project;

/// The actions of `kind` the server offers for `path` at `range`.
fn actions(lsp: &mut Lsp, path: &Path, only: Option<&str>, range: &Value) -> Vec<Value> {
    let context = match only {
        Some(kind) => json!({ "diagnostics": [], "only": [kind] }),
        None => json!({ "diagnostics": [] }),
    };
    let reply = lsp.request(
        "textDocument/codeAction",
        &json!({ "textDocument": { "uri": uri(path) }, "range": range, "context": context }),
    );
    reply["result"].as_array().expect("actions").clone()
}

fn at(line: u32, character: u32) -> Value {
    json!({ "start": { "line": line, "character": character }, "end": { "line": line, "character": character } })
}

/// The new text of each document an edit changes, by URI.
fn texts(edit: &Value) -> Vec<(String, Value)> {
    assert_eq!(
        edit["changeAnnotations"]["flick.safe-fixes"]["needsConfirmation"], true,
        "{edit}"
    );
    (edit["documentChanges"].as_array().expect("changes").iter())
        .map(|c| {
            (
                c["textDocument"]["uri"].as_str().expect("uri").to_owned(),
                c["edits"].clone(),
            )
        })
        .collect()
}

#[test]
fn a_parameter_swap_reaches_the_calls_of_other_modules_as_a_preview() {
    let main =
        "module App.Main exposing (later)\n\nlater : Int -> Int -> Int\nlet later = (_2 - _1)\n";
    let use_ = "module App.Use exposing (used)\n\nimport App.Main exposing (later)\n\nused : Int\nlet used = later 3 10\n";
    let dir = project(
        "lsp_swap_preview",
        &[
            ("flick.toml", LIB),
            ("src/App/Main.fl", main),
            ("src/App/Use.fl", use_),
        ],
    );
    let path = dir.join("src/App/Main.fl");
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&path), "languageId": "flick", "version": 5, "text": main } }));
    let _ = lsp.diagnostics(&uri(&path));
    let swap = (actions(&mut lsp, &path, None, &at(3, 13)).into_iter())
        .find(|a| a["kind"] == "refactor.rewrite.signature")
        .expect("the swap");
    let changed = texts(&swap["edit"]);
    assert_eq!(changed.len(), 2, "{swap}");
    let of_use = &changed
        .iter()
        .find(|(u, _)| *u == uri(&dir.join("src/App/Use.fl")))
        .expect("the call")
        .1;
    let replaced: Vec<&str> = of_use
        .as_array()
        .expect("edits")
        .iter()
        .map(|e| e["newText"].as_str().expect("text"))
        .collect();
    assert_eq!(replaced, ["10", "3"]);
    lsp.close();
}

#[test]
fn the_workspace_fixes_reach_every_member() {
    let root = "schema-version = 1\n\n[workspace]\nmembers = [\"a\", \"b\"]\n";
    let source = |module: &str| {
        format!(
            "module {module} exposing (doubled)\n\ndoubled : List Int -> List Int\nlet doubled xs = List.map (fun x -> x * 2) xs\n"
        )
    };
    let (a, b) = (source("A.Main"), source("B.Main"));
    let dir = project(
        "lsp_workspace_fixes",
        &[
            ("flick.toml", root),
            ("a/flick.toml", LIB),
            ("a/src/A/Main.fl", &a),
            ("b/flick.toml", LIB),
            ("b/src/B/Main.fl", &b),
        ],
    );
    let path = dir.join("a/src/A/Main.fl");
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&path), "languageId": "flick", "version": 1, "text": a } }));
    let _ = lsp.diagnostics(&uri(&path));
    let fix = (actions(&mut lsp, &path, Some("source.flick.workspace"), &at(0, 0)).into_iter())
        .find(|a| a["kind"] == "source.flick.workspace")
        .expect("a workspace fix");
    let changed = texts(&fix["edit"]);
    assert_eq!(changed.len(), 2, "{fix}");
    for (_, edits) in &changed {
        assert!(
            edits[0]["newText"]
                .as_str()
                .expect("text")
                .contains("List.map (* 2) xs"),
            "{edits}"
        );
    }
    lsp.close();
}

#[test]
fn legacy_names_are_renamed_as_the_migration_does() {
    let main = "module App.Main exposing (run)\n\nrun : Int -> Int\nlet run n =\n  let _1 = n + 1\n  _1 * 2\n";
    let dir = project(
        "lsp_migrate",
        &[("flick.toml", LIB), ("src/App/Main.fl", main)],
    );
    let path = dir.join("src/App/Main.fl");
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&path), "languageId": "flick", "version": 2, "text": main } }));
    let _ = lsp.diagnostics(&uri(&path));
    let migrate = (actions(&mut lsp, &path, Some("source.flick.migrate"), &at(0, 0)).into_iter())
        .find(|a| a["kind"] == "source.flick.migrate")
        .expect("the migration");
    let changed = texts(&migrate["edit"]);
    let renamed = changed[0].1[0]["newText"].as_str().expect("text");
    assert_eq!(renamed, main.replace("_1", "legacy_1"));
    lsp.close();
}
