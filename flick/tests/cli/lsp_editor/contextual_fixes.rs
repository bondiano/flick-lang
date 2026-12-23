use super::*;

#[test]
fn contextual_fixes_follow_unsaved_return_types() {
    let source = "module App.Main exposing (..)\n\ntwice : Int -> Int\nlet twice x = x + x\n\nf : Option Int -> Option Int\nlet f n = Some (twice /* 🦀 */ n)\n";
    let dir = project(
        "lsp_contextual_fixes",
        &[("flick.toml", LIB), ("src/App/Main.fl", source)],
    );
    let file = uri(&dir.join("src/App/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &file, source);
    let change = |version, text: &str| {
        json!({
            "textDocument": { "uri": file, "version": version },
            "contentChanges": [{ "text": text }]
        })
    };
    let fixes = |lsp: &mut Lsp, code: &str| {
        let diagnostics = lsp.diagnostics(&file);
        let d = diagnostics
            .iter()
            .find(|d| d["code"] == code)
            .expect("diagnostic");
        let request = json!({
            "textDocument": {"uri": file}, "range": d["range"], "context": {"diagnostics": [d]}
        });
        let reply = lsp.request("textDocument/codeAction", &request);
        reply["result"].as_array().expect("actions").clone()
    };
    let actions = fixes(&mut lsp, "FLICK-T003");
    let q = actions
        .iter()
        .find(|a| a["title"] == "propagate with `?`")
        .expect("propagation");
    assert_ne!(q["isPreferred"], true);
    let propagated = apply_action(source, &file, q);
    assert_eq!(propagated, source.replace("*/ n)", "*/ n?)"));
    lsp.notify("textDocument/didChange", &change(2, &propagated));
    assert!(lsp.diagnostics(&file).is_empty());

    let plain = source
        .replace("-> Option Int", "-> Int")
        .replace("Some (twice /* 🦀 */ n)", "twice n");
    lsp.notify("textDocument/didChange", &change(3, &plain));
    let actions = fixes(&mut lsp, "FLICK-T003");
    assert!(!actions.iter().any(|a| a["title"] == "propagate with `?`"));
    let m = actions
        .iter()
        .find(|a| a["title"] == "handle with `match`")
        .expect("match");
    assert_eq!(
        apply_action(&plain, &file, m),
        plain.replace(
            "twice n",
            "twice (match n with | Some value -> value | None -> todo)"
        )
    );

    let missing =
        "module App.Main exposing (..)\n\nf : Float -> String\nlet f n = describe n \"x\"\n";
    lsp.notify("textDocument/didChange", &change(4, missing));
    let actions = fixes(&mut lsp, "FLICK-T001");
    let stub = actions
        .iter()
        .find(|a| a["title"] == "define `describe`")
        .expect("stub");
    assert_eq!(stub["isPreferred"], false);
    assert!(apply_action(missing, &file, stub).contains("describe : Float -> String -> String\n"));
    lsp.notify(
        "textDocument/didClose",
        &json!({ "textDocument": { "uri": file } }),
    );
    lsp.close();
}
