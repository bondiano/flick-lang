//! A read at an unproven index over the protocol: the error is at the read,
//! names the bound that is missing, and goes once the condition has it.

use super::*;

const MAIN: &str = "module App.Main exposing (..)

import List

pick : Int -> List Int -> (String, Int)
let pick i xs = (\"🦔\", if i >= 0 then List.get_proven i xs else 0)
";

#[test]
fn an_unproven_index_is_reported_until_its_bound_is_checked() {
    let dir = project(
        "lsp_proven_index",
        &[("flick.toml", LIB), ("src/App/Main.fl", MAIN)],
    );
    let main = dir.join("src/App/Main.fl");
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &uri(&main), MAIN);
    let reported = lsp.diagnostics(&uri(&main));
    let error = &reported[0];
    assert_eq!(error["code"], "FLICK-T142", "{reported:?}");
    let message = error["message"].as_str().expect("a message");
    assert!(message.contains("`i < List.length xs`"), "{message}");
    assert!(!message.contains("`i >= 0`"), "{message}");
    let read = "List.get_proven i xs";
    let at = MAIN.find(read).expect("the read");
    assert_eq!(
        error["range"],
        json!({ "start": position(MAIN, at), "end": position(MAIN, at + read.len()) })
    );
    let checked = MAIN.replace("i >= 0", "i >= 0 && i < List.length xs");
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": uri(&main), "version": 2 },
            "contentChanges": [{ "text": checked }]
        }),
    );
    assert_eq!(lsp.diagnostics(&uri(&main)), [] as [Value; 0]);
}

const BINARY_SEARCH: &str = "module App.Main exposing (..)

import List

binary_search : Int -> List Int -> Option Int
let binary_search target values =
  let mut low = 0
  let mut high = List.length values
  loop {
    if low >= high then break None
    let middle = low + (high - low) / 2
    let value = List.get_proven middle values
    if value == target then break (Some middle)
    if value < target then low = middle + 1 else high = middle
  }
";

#[test]
fn binary_search_loop_bounds_edit_cycle() {
    let dir = project(
        "lsp_proven_loop_bounds",
        &[("flick.toml", LIB), ("src/App/Main.fl", BINARY_SEARCH)],
    );
    let main = dir.join("src/App/Main.fl");
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &uri(&main), BINARY_SEARCH);
    assert_eq!(
        lsp.diagnostics(&uri(&main)),
        [] as [Value; 0],
        "accepted Binary Search has no diagnostics"
    );

    // Edit 1: weaken `low >= high` to `low > high` -> FLICK-T142 on the read.
    let weak = BINARY_SEARCH.replace("low >= high", "low > high");
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": uri(&main), "version": 2 },
            "contentChanges": [{ "text": weak }]
        }),
    );
    let reported = lsp.diagnostics(&uri(&main));
    assert_eq!(reported.len(), 1, "{reported:?}");
    let error = &reported[0];
    assert_eq!(error["code"], "FLICK-T142", "{reported:?}");
    let message = error["message"].as_str().expect("message");
    assert!(
        message.contains("`middle >= 0` and `middle < List.length values`"),
        "{message}"
    );
    assert!(message.contains("`List.get middle values`"), "{message}");
    let read = "List.get_proven middle values";
    let at = weak.find(read).expect("read");
    assert_eq!(
        error["range"],
        json!({ "start": position(&weak, at), "end": position(&weak, at + read.len()) })
    );

    // Edit 2: restore `low >= high` -> diagnostics clear.
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": uri(&main), "version": 3 },
            "contentChanges": [{ "text": BINARY_SEARCH }]
        }),
    );
    assert_eq!(lsp.diagnostics(&uri(&main)), [] as [Value; 0]);

    // Edit 3: inject `low = -1; continue` -> FLICK-T142 on the read, then restore.
    let bad_cont = BINARY_SEARCH.replace(
        "    if value < target then low = middle + 1 else high = middle",
        "    if value == 0 then {\n      low = -1\n      continue\n    }\n    if value < target then low = middle + 1 else high = middle",
    );
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": uri(&main), "version": 4 },
            "contentChanges": [{ "text": bad_cont }]
        }),
    );
    let reported = lsp.diagnostics(&uri(&main));
    assert_eq!(reported.len(), 1, "{reported:?}");
    assert_eq!(reported[0]["code"], "FLICK-T142", "{reported:?}");

    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": uri(&main), "version": 5 },
            "contentChanges": [{ "text": BINARY_SEARCH }]
        }),
    );
    assert_eq!(lsp.diagnostics(&uri(&main)), [] as [Value; 0]);
}
