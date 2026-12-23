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
