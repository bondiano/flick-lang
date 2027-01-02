use super::*;

const SOURCE: &str = "module App.Notes exposing (..)

/// Doubles a number; see dou
double : Float -> Float
let double n = n * 2 // calls dou
/* block about dou */
label : String
let label = \"dou\"

value : Float
let value = dou
";

#[test]
fn comments_doc_comments_and_strings_offer_no_completion() {
    let dir = project(
        "lsp_completion_prose",
        &[("flick.toml", LIB), ("src/App/Notes.fl", SOURCE)],
    );
    let file = dir.join("src/App/Notes.fl");
    let doc = json!({ "uri": uri(&file) });
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": SOURCE } }));
    let labels = |lsp: &mut Lsp, at: usize| -> Vec<String> {
        let completion = lsp.request(
            "textDocument/completion",
            &json!({ "textDocument": doc, "position": position(SOURCE, at) }),
        );
        completion["result"]
            .as_array()
            .expect("items")
            .iter()
            .filter_map(|i| i["label"].as_str().map(str::to_owned))
            .collect()
    };
    for needle in ["see dou", "calls dou", "about dou", "\"dou"] {
        let at = SOURCE.find(needle).expect("occurs") + needle.len();
        assert!(labels(&mut lsp, at).is_empty(), "{needle}");
    }
    let at = SOURCE.rfind("dou").expect("occurs") + 3;
    assert!(
        labels(&mut lsp, at).iter().any(|l| l == "double"),
        "code still completes"
    );
    lsp.close();
}

#[test]
fn bare_type_completion_and_quick_fix_apply_the_same_import() {
    let src = "module App.Main exposing (keep)\n\nkeep : NonEmpty Int -> NonEmpty Int\nlet keep xs = xs\n";
    let dir = project(
        "lsp_type_import",
        &[("flick.toml", LIB), ("src/App/Main.fl", src)],
    );
    let file = uri(&dir.join("src/App/Main.fl"));
    let doc = json!({ "uri": file });
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": file, "languageId": "flick", "version": 1, "text": src } }));
    let diagnostics = lsp.diagnostics(&file);
    let unknown = diagnostics
        .iter()
        .find(|d| d["code"] == "FLICK-T001")
        .expect("unknown type");
    let reply = lsp.request(
        "textDocument/completion",
        &json!({ "textDocument": doc, "position": unknown["range"]["end"] }),
    );
    let item = reply["result"]
        .as_array()
        .expect("completions")
        .iter()
        .find(|c| c["label"] == "NonEmpty" && c["kind"] == 7)
        .expect("type");
    assert!(item.get("insertText").is_none(), "{item}");
    let actions = lsp.request(
        "textDocument/codeAction",
        &json!({ "textDocument": doc, "range": unknown["range"], "context": { "diagnostics": [unknown] } }),
    );
    let fix = actions["result"]
        .as_array()
        .expect("actions")
        .iter()
        .find(|a| a["title"] == "import `NonEmpty` from `NonEmpty`")
        .expect("import");
    assert_eq!(fix["kind"], "quickfix");
    let edits = &fix["edit"]["changes"][&file];
    assert_eq!(edits, &item["additionalTextEdits"]);
    assert_eq!(edits.as_array().expect("edits").len(), 1);
    let edit = &edits[0];
    assert_eq!(edit["newText"], "\n\nimport NonEmpty exposing (NonEmpty)");
    let mut fixed = src.to_owned();
    fixed.replace_range(
        byte_offset(src, &edit["range"]["start"])..byte_offset(src, &edit["range"]["end"]),
        edit["newText"].as_str().expect("import"),
    );
    lsp.notify("textDocument/didChange", &json!({ "textDocument": { "uri": file, "version": 2 }, "contentChanges": [{ "text": fixed }] }));
    assert_eq!(lsp.diagnostics(&file), Vec::<Value>::new(), "{fixed}");
    lsp.notify("textDocument/didClose", &json!({ "textDocument": doc }));
    lsp.close();
}

#[test]
fn import_completion_tracks_project_modules_and_unsaved_exposing_lists() {
    let main = "module App.Main exposing (..)\n\nimport App.Lexer\nimport App.\nimport List\n\nlet local = 1\n";
    let parser = "module App.Parser exposing (Parsed, parse)

type alias Parsed = String

parse : String -> Parsed
let parse s = hidden s

hidden : String -> String
let hidden s = s
";
    let dir = project(
        "lsp_import_completion",
        &[
            ("flick.toml", LIB),
            ("src/App/Main.fl", main),
            ("src/App/Parser.fl", parser),
            (
                "src/App/Lexer.fl",
                "module App.Lexer exposing (..)\n\nlet token = 1\n",
            ),
        ],
    );
    let file = uri(&dir.join("src/App/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &file, main);
    let complete = |lsp: &mut Lsp, text: &str, suffix: &str| {
        let at = text.find(suffix).expect("cursor");
        let reply = lsp.request(
            "textDocument/completion",
            &json!({ "textDocument": { "uri": file }, "position": position(text, at) }),
        );
        reply["result"].as_array().expect("items").clone()
    };
    let modules = complete(&mut lsp, main, "\nimport List");
    assert!(
        modules.iter().any(|i| i["label"] == "Parser"),
        "{modules:?}"
    );
    assert!(
        modules
            .iter()
            .all(|i| i["kind"] == 9 && i["label"] != "Main"),
        "{modules:?}"
    );

    for (version, prefix) in [(2, ""), (3, "pa")] {
        let text = main.replace("App.\n", &format!("App.Parser exposing ({prefix})\n"));
        lsp.notify("textDocument/didChange", &json!({ "textDocument": { "uri": file, "version": version }, "contentChanges": [{ "text": text }] }));
        let items = complete(&mut lsp, &text, ")\nimport List");
        assert!(
            items
                .iter()
                .any(|i| i["label"] == "parse" && i["kind"] == 3),
            "{items:?}"
        );
        if prefix.is_empty() {
            assert!(
                items
                    .iter()
                    .any(|i| i["label"] == "Parsed" && i["kind"] == 7),
                "{items:?}"
            );
        }
        for item in items {
            assert!(
                matches!(item["label"].as_str(), Some("parse" | "Parsed")),
                "{item}"
            );
            assert!(item.get("insertText").is_none(), "{item}");
            assert!(item.get("additionalTextEdits").is_none(), "{item}");
        }
    }
    lsp.notify(
        "textDocument/didClose",
        &json!({ "textDocument": { "uri": file } }),
    );
    lsp.close();
}

#[test]
fn completion_after_multibyte_characters_preserves_auto_imports() {
    let helpers =
        "module App.Helpers exposing (shout)\n\nshout : String -> String\nlet shout s = s\n";
    let main = "module App.Main exposing (go)\n\nlet go = 0\n";
    let dir = project(
        "lsp_completion_unicode",
        &[
            ("flick.toml", LIB),
            ("src/App/Helpers.fl", helpers),
            ("src/App/Main.fl", main),
        ],
    );
    let file = dir.join("src/App/Main.fl");
    let doc = json!({ "uri": uri(&file) });
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": main } }));
    for (version, (separator, prefix)) in ['д', '界', '🦀']
        .into_iter()
        .flat_map(|c| ["", "sho"].map(|prefix| (c, prefix)))
        .enumerate()
    {
        let text = format!("module App.Main exposing (go)\n\nlet go = {separator}{prefix}\n");
        lsp.notify("textDocument/didChange", &json!({ "textDocument": { "uri": uri(&file), "version": version + 2 }, "contentChanges": [{ "text": text }] }));
        let reply = lsp.request(
            "textDocument/completion",
            &json!({ "textDocument": doc, "position": position(&text, text.len() - 1) }),
        );
        let shout = reply["result"]
            .as_array()
            .unwrap_or_else(|| panic!("{reply}"))
            .iter()
            .find(|item| item["label"] == "shout");
        assert_eq!(
            shout.map(|item| item["insertText"].as_str().expect("snippet")),
            (!prefix.is_empty()).then_some("App.Helpers.shout ${1:s}"),
            "{separator}{prefix}: {reply}"
        );
    }
    lsp.close();
}

#[test]
fn completions_carry_docs_snippets_order_and_imports() {
    let helpers = "module App.Helpers exposing (shout)\n\nshout : String -> String\nlet shout s = s ++ \"!\"\n";
    let main = "module App.Main exposing (go)\n\nimport String\n\ngo : Float -> String\nlet go count =\n  sho\n";
    let dir = project(
        "lsp_completion_rich",
        &[
            ("flick.toml", LIB),
            ("src/App/Notes.fl", SOURCE),
            ("src/App/Helpers.fl", helpers),
            ("src/App/Main.fl", main),
        ],
    );
    let notes = dir.join("src/App/Notes.fl");
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&notes), "languageId": "flick", "version": 1, "text": SOURCE } }));
    let at = SOURCE.rfind("dou").expect("occurs") + 3;
    let items = lsp.request(
        "textDocument/completion",
        &json!({ "textDocument": { "uri": uri(&notes) }, "position": position(SOURCE, at) }),
    );
    let items = items["result"].as_array().expect("items").clone();
    let double = items
        .iter()
        .find(|i| i["label"] == "double")
        .expect("double");
    assert_eq!(
        double["documentation"]["value"],
        "Doubles a number; see dou"
    );
    assert_eq!(double["insertText"], "double ${1:n}");
    assert_eq!(double["insertTextFormat"], 2);
    assert!(double["sortText"].as_str().expect("sort").starts_with('1'));

    let file = dir.join("src/App/Main.fl");
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": main } }));
    let at = main.rfind("sho").expect("occurs") + 3;
    let items = lsp.request(
        "textDocument/completion",
        &json!({ "textDocument": { "uri": uri(&file) }, "position": position(main, at) }),
    );
    let shout = items["result"]
        .as_array()
        .expect("items")
        .iter()
        .find(|i| i["label"] == "shout")
        .unwrap_or_else(|| panic!("{items}"))
        .clone();
    assert_eq!(shout["insertText"], "App.Helpers.shout ${1:s}");
    assert_eq!(
        shout["additionalTextEdits"][0]["newText"],
        "\nimport App.Helpers"
    );
    assert!(shout["sortText"].as_str().expect("sort").starts_with('4'));
    lsp.close();
}

#[test]
fn completion_ranks_by_the_current_text_and_imports_in_utf16() {
    let helpers = "module App.Helpers exposing (count, shout)\n\ncount : String -> Float\nlet count s = 1\n\nshout : String -> String\nlet shout s = s\n";
    // the argument after a string of multi-byte characters takes `taken`
    let main = |import: &str, taken: &str| {
        format!(
            "module App.Main exposing (go)\n{import}\npair : String -> {taken} -> String\nlet pair a b = a\n\ngo : Unit -> String\nlet go () =\n  pair \"🦀界д\" co\n"
        )
    };
    let first = main("", "Float");
    let dir = project(
        "lsp_completion_ranked",
        &[
            ("flick.toml", LIB),
            ("src/App/Helpers.fl", helpers),
            ("src/App/Main.fl", &first),
        ],
    );
    let file = dir.join("src/App/Main.fl");
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": first } }));
    let count = |lsp: &mut Lsp, text: &str| {
        let reply = lsp.request(
            "textDocument/completion",
            &json!({ "textDocument": { "uri": uri(&file) }, "position": position(text, text.len() - 1) }),
        );
        let items = reply["result"]
            .as_array()
            .unwrap_or_else(|| panic!("{reply}"));
        let item = |label: &str| items.iter().find(|i| i["label"] == label).cloned();
        assert!(item("pair").is_some() && item("go").is_some(), "{reply}");
        item("count").unwrap_or_else(|| panic!("{reply}"))
    };
    // `count` gives a `Float`: it fits, and keeps its import
    let fits = count(&mut lsp, &first);
    assert_eq!(fits["sortText"], "4count");
    assert_eq!(fits["insertText"], "App.Helpers.count ${1:s}");
    assert_eq!(
        fits["additionalTextEdits"][0]["newText"],
        "\n\nimport App.Helpers"
    );
    // an edit makes the argument a `String`: `count` goes after what fits
    let second = main("", "String");
    lsp.notify("textDocument/didChange", &json!({ "textDocument": { "uri": uri(&file), "version": 2 }, "contentChanges": [{ "text": second }] }));
    let misfit = count(&mut lsp, &second);
    assert_eq!(misfit["sortText"], "9count");
    assert_eq!(misfit["additionalTextEdits"], fits["additionalTextEdits"]);
    // imported, it is the module's name, with no edit, and fits again
    let third = main("\nimport App.Helpers exposing (count)\n", "Float");
    lsp.notify("textDocument/didChange", &json!({ "textDocument": { "uri": uri(&file), "version": 3 }, "contentChanges": [{ "text": third }] }));
    let imported = count(&mut lsp, &third);
    assert_eq!(imported["sortText"], "2count");
    assert!(imported.get("additionalTextEdits").is_none(), "{imported}");
    lsp.close();
}
