//! Formatting writes the canonical function forms the analysis of the open
//! documents verifies, as `flick fmt` does (#1396).

use std::fs;
use std::path::Path;

use serde_json::{Value, json};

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
    let canonical = MAIN.replace(
        "let bump xs = List.map (fun x ->   x + App.Domain.step) xs",
        "let bump = List.map (+ App.Domain.step) _",
    );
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
        fixed.contains("let doubled = List.map (* 2) _")
            && fixed.contains("let names = List.map .name _"),
        "{fixed}"
    );
}

/// The project's safe fixes as one previewed workspace edit, the shorter
/// forms alone by their family, and the fixes inside a selection.
#[test]
fn project_selection_and_canonical_fixes_are_scoped_and_previewed() {
    let main = "module App.Main exposing (run)

import App.Domain exposing (names)

doubled : List Int -> List Int
let doubled xs = List.map (fun x -> x * 2) xs

halved : List Int -> List Int
let halved xs = List.map (fun x -> x / 2) xs

run : List Int -> List Int
let run xs = halved (doubled xs)
";
    let domain = "module App.Domain exposing (names)

names : List { name : String } -> List String
let names people = List.map (fun p -> p.name) people
";
    let dir = project(
        "lsp_fix_scopes",
        &[
            ("flick.toml", LIB),
            ("src/App/Main.fl", main),
            ("src/App/Domain.fl", domain),
        ],
    );
    let (main_path, domain_path) = (dir.join("src/App/Main.fl"), dir.join("src/App/Domain.fl"));
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&main_path), "languageId": "flick", "version": 3, "text": main } }));
    let _ = lsp.diagnostics(&uri(&main_path));
    let ask = |lsp: &mut Lsp, only: &str, range: Value| {
        let reply = lsp.request(
            "textDocument/codeAction",
            &json!({ "textDocument": { "uri": uri(&main_path) }, "range": range, "context": { "diagnostics": [], "only": [only] } }),
        );
        reply["result"].as_array().expect("actions").clone()
    };
    let nowhere =
        json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 0 } });
    let project_fix = (ask(&mut lsp, "source.flick.project", nowhere.clone()).into_iter())
        .find(|a| a["kind"] == "source.flick.project")
        .expect("a project fix");
    let edit = &project_fix["edit"];
    assert_eq!(
        edit["changeAnnotations"]["flick.safe-fixes"]["needsConfirmation"],
        true
    );
    let changes = edit["documentChanges"].as_array().expect("changes");
    assert_eq!(changes.len(), 2, "{edit}");
    let change_of = |path: &Path| {
        (changes.iter())
            .find(|c| c["textDocument"]["uri"] == uri(path))
            .unwrap_or_else(|| panic!("a change to {}", path.display()))
    };
    // the open document by its version, the closed one by none
    assert_eq!(change_of(&main_path)["textDocument"]["version"], 3);
    assert_eq!(
        change_of(&domain_path)["textDocument"]["version"],
        Value::Null
    );
    let text_of = |path: &Path| {
        change_of(path)["edits"][0]["newText"]
            .as_str()
            .expect("text")
            .to_owned()
    };
    let (main_fixed, domain_fixed) = (text_of(&main_path), text_of(&domain_path));
    // the shorter forms alone, by their own family
    let shorter = ask(&mut lsp, "source.fixAll.flick.canonical", nowhere);
    assert!(
        shorter
            .iter()
            .any(|a| a["kind"] == "source.fixAll.flick.canonical"),
        "{shorter:?}"
    );
    // a selection over `doubled` takes its fix and leaves `halved`'s
    let selection =
        json!({ "start": { "line": 4, "character": 0 }, "end": { "line": 5, "character": 50 } });
    let selected = (ask(&mut lsp, "refactor.rewrite", selection).into_iter())
        .find(|a| a["title"] == "make the safe fixes in the selection")
        .expect("a selection fix");
    let edits = selected["edit"]["documentChanges"][0]["edits"]
        .as_array()
        .expect("edits");
    assert_eq!(edits.len(), 1, "{selected}");
    // the declaration's own fix, which a later pass follows with the section
    assert_eq!(edits[0]["newText"], "= List.map (fun x -> x * 2) _");
    lsp.close();
    let cli = flick_in(&dir, &["check", "--fix"]);
    assert!(cli.status.success(), "{cli:?}");
    assert_eq!(main_fixed, fs::read_to_string(&main_path).expect("main"));
    assert_eq!(
        domain_fixed,
        fs::read_to_string(&domain_path).expect("domain")
    );
}

#[test]
fn formatting_clause_functions_matches_the_cli_and_preserves_surrounding_sections() {
    let source = "module App.Main exposing (choose, explicit, section)

choose : Option Int -> Option Int -> Int
let choose = fun
      | Some x ,Some y when x>0 -> x + y
      | _ ,_ -> 0

explicit : Option Int -> Int
let explicit = fun x ->
  match x with
  | Some n -> n
  | None -> 0

section : Option Int -> Int
let section = (match _ with
  | Some n -> n
  | None -> 0)
";
    let dir = project(
        "lsp_clause_format",
        &[("flick.toml", LIB), ("src/App/Main.fl", source)],
    );
    let path = dir.join("src/App/Main.fl");
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&path), "languageId": "flick", "version": 1, "text": source } }));
    let _ = lsp.diagnostics(&uri(&path));
    let request = json!({ "textDocument": { "uri": uri(&path) }, "options": { "tabSize": 2, "insertSpaces": true } });
    let format = lsp.request("textDocument/formatting", &request);
    let incomplete = source.replace("Some y when x>0 -> x + y", "");
    lsp.notify(
        "textDocument/didChange",
        &json!({ "textDocument": { "uri": uri(&path), "version": 2 }, "contentChanges": [{ "text": incomplete }] }),
    );
    assert!(!lsp.diagnostics(&uri(&path)).is_empty());
    let refused = lsp.request("textDocument/formatting", &request);
    assert_eq!(refused["result"], Value::Null, "{refused}");
    lsp.close();
    let edited = format["result"][0]["newText"]
        .as_str()
        .expect("formatted document");
    assert!(
        edited.contains("let choose = fun\n  | Some x, Some y when x > 0 -> x + y\n  | _, _ -> 0"),
        "{edited}"
    );
    assert!(edited.contains("match _ with"), "{edited}");
    assert_eq!(edited.matches("= fun\n").count(), 1, "{edited}");
    let out = flick_in(&dir, &["fmt", "src/App/Main.fl"]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(fs::read_to_string(path).expect("formatted file"), edited);
}
