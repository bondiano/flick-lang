use super::*;

#[test]
fn debug_references_use_open_sources_and_highlights_stay_in_the_file() {
    let saved = "module App.Main exposing (..)\n\nimport App.Other\n\nrun : Int -> Int\nlet run = App.Other.run\n";
    let edited = r#"module App.Main exposing (..)

import App.Other

// todo echo
run : Int -> Int
let run n = if "𝄞 todo" == show n then echo (App.Other.run n) else todo "echo"
"#;
    let other = "module App.Other exposing (..)\n\nrun : Int -> Int\nlet run n = if n > 0 then echo n else todo\n";
    let dir = project(
        "lsp_debug_sites",
        &[
            ("flick.toml", LIB),
            ("src/App/Main.fl", saved),
            ("src/App/Other.fl", other),
        ],
    );
    let file = uri(&dir.join("src/App/Main.fl"));
    let dep = uri(&dir.join("src/App/Other.fl"));
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &file, edited);
    for (word, needle) in [("echo", "echo ("), ("todo", "todo \"")] {
        let start = edited.find(needle).expect("expression");
        let here = json!({
            "start": position(edited, start),
            "end": position(edited, start + word.len())
        });
        let params = json!({
            "textDocument": { "uri": file }, "position": position(edited, start + 1),
            "context": { "includeDeclaration": false }
        });
        let refs = lsp.request("textDocument/references", &params);
        let found = refs["result"].as_array().expect("references");
        assert_eq!(found.len(), 2, "{refs}");
        assert!(
            found.contains(&json!({"uri": file, "range": here})),
            "{refs}"
        );
        let at = other.find(word).expect("other keyword");
        assert!(
            found.contains(&json!({"uri": dep, "range": {
                "start": position(other, at), "end": position(other, at + word.len())
            }})),
            "{refs}"
        );
        let marks = lsp.request("textDocument/documentHighlight", &params);
        assert_eq!(marks["result"], json!([{"range": here, "kind": 1}]));
    }
    lsp.close();
}
