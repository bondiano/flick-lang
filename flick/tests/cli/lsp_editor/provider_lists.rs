use std::cmp::Reverse;

use super::*;

/// A `provide` block that holds only another one is FLICK-T141 at the
/// outer `provide`, and its quick fix writes one provider list.
#[test]
fn nested_provide_blocks_quick_fix_writes_one_list() {
    let text = "module App.Main exposing (run)

service Log =
  write : String ->{} Unit

service Clock =
  now : Unit ->{} Int

run : Log.Impl -> Clock.Impl -> Unit ->{} Int
let run log clock () =
  provide Log log {
    provide Clock clock { Clock.now () }
  }
";
    let dir = project(
        "lsp_provider_lists",
        &[("flick.toml", LIB), ("src/App/Main.fl", text)],
    );
    let file = dir.join("src/App/Main.fl");
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": text } }));
    let reported = lsp.diagnostics(&uri(&file));
    let t141 = reported
        .iter()
        .find(|d| d["code"] == "FLICK-T141")
        .unwrap_or_else(|| panic!("{reported:?}"));
    assert_eq!(t141["severity"], 1, "an error under the default level");
    assert_eq!(
        t141["range"],
        json!({ "start": { "line": 10, "character": 2 }, "end": { "line": 10, "character": 9 } })
    );
    let actions = lsp.request(
        "textDocument/codeAction",
        &json!({ "textDocument": { "uri": uri(&file) }, "range": t141["range"], "context": { "diagnostics": [t141] } }),
    );
    let fix = (actions["result"].as_array().expect("actions").iter())
        .find(|a| a["title"] == "write the providers as one list")
        .unwrap_or_else(|| panic!("{actions}"));
    assert_eq!(fix["kind"], "quickfix");
    let mut edits: Vec<(usize, usize, &str)> = (fix["edit"]["changes"][uri(&file)].as_array())
        .expect("edits")
        .iter()
        .map(|e| {
            let start = byte_offset(text, &e["range"]["start"]);
            let end = byte_offset(text, &e["range"]["end"]);
            (start, end, e["newText"].as_str().expect("text"))
        })
        .collect();
    edits.sort_by_key(|&(start, ..)| Reverse(start));
    let mut fixed = text.to_owned();
    for (start, end, new) in edits {
        fixed.replace_range(start..end, new);
    }
    assert!(
        fixed
            .ends_with("let run log clock () =\n  provide Log log, Clock clock { Clock.now () }\n"),
        "{fixed}"
    );
    lsp.close();
}
