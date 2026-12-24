//! A revealed secret in a log message over the protocol: the warning is at the
//! message, leads to the reveal and to each name on the way, holds no text of
//! the secret, has no fix, and goes once the message shows the masked value.

use super::*;

const MAIN: &str = "module App.Main exposing (..)

import Log exposing (Log)
import Redacted

report : Unit ->{Log} Unit
let report () =
  let secret = Redacted.make \"hunter2-canary\"
  let token = Redacted.reveal secret
  Log.info \"🦔 token \\{token}\"
";

#[test]
fn a_logged_secret_is_reported_with_its_path_until_it_is_masked() {
    let dir = project(
        "lsp_logged_secret",
        &[("flick.toml", LIB), ("src/App/Main.fl", MAIN)],
    );
    let main = dir.join("src/App/Main.fl");
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &uri(&main), MAIN);
    let reported = lsp.diagnostics(&uri(&main));
    let [warning] = &reported[..] else {
        panic!("{reported:?}");
    };
    assert_eq!(warning["code"], "FLICK-T143");
    assert_eq!(warning["severity"], 2);
    let text = |range: &Value| {
        let (start, end) = (&range["start"], &range["end"]);
        MAIN[byte_offset(MAIN, start)..byte_offset(MAIN, end)].to_owned()
    };
    assert_eq!(text(&warning["range"]), "\"🦔 token \\{token}\"");
    let path: Vec<_> = (warning["relatedInformation"].as_array().expect("related"))
        .iter()
        .map(|r| text(&r["location"]["range"]))
        .collect();
    assert_eq!(path, ["Redacted.reveal secret", "token"]);
    assert!(!warning.to_string().contains("canary"), "{warning}");
    let actions = lsp.request(
        "textDocument/codeAction",
        &json!({ "textDocument": { "uri": uri(&main) }, "range": warning["range"], "context": { "diagnostics": [warning] } }),
    );
    let fixes = (actions["result"].as_array().into_iter().flatten())
        .filter(|a| a["diagnostics"].to_string().contains("FLICK-T143"));
    assert_eq!(fixes.count(), 0, "{actions}");
    let masked = MAIN
        .replace("  let token = Redacted.reveal secret\n", "")
        .replace("\\{token}", "\\{show secret}");
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": uri(&main), "version": 2 },
            "contentChanges": [{ "text": masked }]
        }),
    );
    assert_eq!(lsp.diagnostics(&uri(&main)), [] as [Value; 0]);
    lsp.close();
}
