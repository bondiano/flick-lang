//! Formatting writes the canonical function forms the analysis of the open
//! documents verifies, as `flick fmt` does (#1396).

use std::fs;

use serde_json::json;

use super::{LIB, Lsp, uri};
use crate::common::{flick_in, project};

const MAIN: &str = "module App.Main exposing (run)

import App.Domain

bump : List Int -> List Int
let bump xs = List.map (fun x ->   x + App.Domain.step) xs

run : List Int -> List Int
let run xs = bump xs
";

/// `step` is only in the unsaved text of `App.Domain`: the shorter form
/// checks against the open document, not the file on disk.
#[test]
fn formatting_writes_the_canonical_forms_of_the_open_documents() {
    let on_disk = "module App.Domain exposing (two)\n\ntwo : Int\nlet two = 2\n";
    let open = "module App.Domain exposing (step)\n\nstep : Int\nlet step = 2\n";
    let dir = project(
        "lsp_canonical_format",
        &[
            ("flick.toml", LIB),
            ("src/App/Domain.fl", on_disk),
            ("src/App/Main.fl", MAIN),
        ],
    );
    let (domain, main) = (dir.join("src/App/Domain.fl"), dir.join("src/App/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    for (path, text) in [(&domain, open), (&main, MAIN)] {
        lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(path), "languageId": "flick", "version": 1, "text": text } }));
    }
    let _ = lsp.diagnostics(&uri(&main));
    let format = lsp.request(
        "textDocument/formatting",
        &json!({ "textDocument": { "uri": uri(&main) }, "options": { "tabSize": 2, "insertSpaces": true } }),
    );
    let canonical = MAIN.replace("(fun x ->   x + App.Domain.step)", "(+ App.Domain.step)");
    assert_eq!(format["result"][0]["newText"], canonical, "{format}");
    lsp.close();
}

/// `source.fixAll.flick` makes every safe fix of the document, as `flick
/// check --fix` does, in one edit that names the document's version.
#[test]
fn fix_all_makes_the_cli_fixes_against_the_documents_version() {
    let main = "module App.Main exposing (run)

doubled : List Int -> List Int
let doubled xs = List.map (fun x -> x * 2) xs

names : List { name : String } -> List String
let names people = List.map (fun p -> p.name) people

run : List Int -> List Int
let run xs = doubled xs
";
    let dir = project(
        "lsp_fix_all",
        &[("flick.toml", LIB), ("src/App/Main.fl", main)],
    );
    let path = dir.join("src/App/Main.fl");
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&path), "languageId": "flick", "version": 7, "text": main } }));
    let _ = lsp.diagnostics(&uri(&path));
    let ask = |lsp: &mut Lsp, only: &str| {
        lsp.request(
            "textDocument/codeAction",
            &json!({ "textDocument": { "uri": uri(&path) }, "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 0 } }, "context": { "diagnostics": [], "only": [only] } }),
        )
    };
    let actions = ask(&mut lsp, "source.fixAll");
    let action = (actions["result"].as_array().expect("actions").iter())
        .find(|a| a["kind"] == "source.fixAll.flick")
        .unwrap_or_else(|| panic!("a fix-all: {actions}"))
        .clone();
    let change = &action["edit"]["documentChanges"][0];
    assert_eq!(change["textDocument"]["version"], 7, "{action}");
    let fixed = change["edits"][0]["newText"].as_str().expect("text");
    // a quick-fix request asks for no fix-all
    let quick = ask(&mut lsp, "quickfix");
    assert!(
        !(quick["result"].as_array().expect("actions").iter())
            .any(|a| a["kind"] == "source.fixAll.flick"),
        "{quick}"
    );
    lsp.close();
    let cli = flick_in(&dir, &["check", "--fix"]);
    assert!(cli.status.success(), "{cli:?}");
    assert_eq!(fixed, fs::read_to_string(&path).expect("read"));
    assert!(
        fixed.contains("List.map (* 2) xs") && fixed.contains("List.map .name people"),
        "{fixed}"
    );
}
