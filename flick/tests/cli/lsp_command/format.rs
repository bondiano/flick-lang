//! Formatting writes the canonical function forms the analysis of the open
//! documents verifies, as `flick fmt` does (#1396).

use serde_json::json;

use super::{LIB, Lsp, uri};
use crate::common::project;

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
