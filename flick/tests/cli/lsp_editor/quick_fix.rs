use super::*;

const UNSIGNED: &str = "module App.Unsigned exposing (..)

service Log =
  write : String ->{} Unit

let double n = n * 2

let say msg = Log.write msg

let pair a b = (a, b)

let describe x = show x

let write = Log.write

main : Unit -> Float
let main () =
  let inc x = x + 1
  inc 1
";

/// The byte offset of an LSP position in ASCII text.
fn offset(text: &str, position: &Value) -> usize {
    let line = usize::try_from(position["line"].as_u64().expect("line")).expect("small");
    let character =
        usize::try_from(position["character"].as_u64().expect("character")).expect("small");
    text.split_inclusive('\n')
        .take(line)
        .map(str::len)
        .sum::<usize>()
        + character
}

#[test]
fn class_import_todo_signature_and_export_actions_work_together() {
    let initial = "module App.Main exposing ()\n\ntype ExprT a =\n  | IntLitT Int : ExprT Int\n  | BoolLitT Bool : ExprT Bool\n  | Numeric a => Add a a : ExprT a\n  | Equals a (a -> b) : ExprT b\n\nevalT : todo\nlet evalT e =\n  match e with\n  | IntLitT n -> n\n  | BoolLitT b -> b\n  | Equals x f -> f x\n  | Add x y -> x + y\n";
    let dir = project(
        "lsp_gadt_actions",
        &[("flick.toml", LIB), ("src/App/Main.fl", initial)],
    );
    let file = dir.join("src/App/Main.fl");
    let document = json!({ "uri": uri(&file) });
    let mut lsp = Lsp::start(&dir);
    let mut text = initial.to_owned();
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": text } }));
    for (version, code, title) in [
        (2, "FLICK-T001", "import `Numeric`"),
        (3, "FLICK-T024", "replace `todo`"),
        (4, "FLICK-R014", "expose `evalT`"),
    ] {
        let diagnostics = lsp.diagnostics(&uri(&file));
        let diagnostic = diagnostics
            .iter()
            .find(|d| d["code"] == code)
            .unwrap_or_else(|| panic!("missing {code}: {diagnostics:?}"));
        let actions = lsp.request(
            "textDocument/codeAction",
            &json!({
                "textDocument": document,
                "range": diagnostic["range"],
                "context": { "diagnostics": [diagnostic] },
            }),
        );
        let action = actions["result"]
            .as_array()
            .expect("actions")
            .iter()
            .find(|a| a["title"].as_str().is_some_and(|t| t.starts_with(title)))
            .unwrap_or_else(|| panic!("missing {title}: {actions:?}"));
        let edit = &action["edit"]["changes"][uri(&file)][0];
        let start = offset(&text, &edit["range"]["start"]);
        let end = offset(&text, &edit["range"]["end"]);
        text.replace_range(start..end, edit["newText"].as_str().expect("replacement"));
        lsp.notify("textDocument/didChange", &json!({ "textDocument": { "uri": uri(&file), "version": version }, "contentChanges": [{ "text": text }] }));
    }
    assert!(text.contains("evalT : forall a. ExprT a -> a"), "{text}");
    assert!(text.contains("module App.Main exposing (evalT)"), "{text}");
    assert!(
        lsp.diagnostics(&uri(&file)).is_empty(),
        "{:?}",
        lsp.diagnostics(&uri(&file))
    );
    lsp.close();
}

#[test]
fn signature_quick_fix_makes_the_module_check() {
    // the unsigned function headers are the subject; as the section T097 gives,
    // the rejected `broken` below would get the signature `String -> String`
    let manifest = format!("{LIB}\n[lint]\nshort-functions = \"off\"\n");
    let dir = project(
        "lsp_signature_fix",
        &[
            ("flick.toml", manifest.as_str()),
            ("src/App/Unsigned.fl", UNSIGNED),
        ],
    );
    let file = dir.join("src/App/Unsigned.fl");
    let doc = json!({ "uri": uri(&file) });
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": UNSIGNED } }));
    let missing: Vec<Value> = lsp
        .diagnostics(&uri(&file))
        .into_iter()
        .filter(|d| d["code"] == "FLICK-T004")
        .collect();
    assert_eq!(missing.len(), 5, "{missing:?}");
    let mut edits = Vec::new();
    for d in &missing {
        let actions = lsp.request(
            "textDocument/codeAction",
            &json!({ "textDocument": doc, "range": d["range"], "context": { "diagnostics": [d] } }),
        );
        let fix = actions["result"]
            .as_array()
            .expect("actions")
            .iter()
            .find(|a| a["diagnostics"][0]["code"] == "FLICK-T004")
            .unwrap_or_else(|| panic!("no quick fix for {d}"));
        assert_eq!(fix["kind"], "quickfix");
        let edit = fix["edit"]["changes"][uri(&file)][0].clone();
        assert_eq!(edit["range"]["start"]["character"], 0, "{edit}");
        edits.push(edit);
    }
    let mut fixed = UNSIGNED.to_owned();
    for edit in edits.iter().rev() {
        let at = offset(&fixed, &edit["range"]["start"]);
        fixed.insert_str(at, edit["newText"].as_str().expect("text"));
    }
    assert!(fixed.contains("write : String ->{Log} Unit\n"), "{fixed}");
    lsp.notify("textDocument/didChange", &json!({ "textDocument": { "uri": uri(&file), "version": 2 }, "contentChanges": [{ "text": fixed }] }));
    assert_eq!(lsp.diagnostics(&uri(&file)), Vec::<Value>::new(), "{fixed}");
    lsp.notify(
        "textDocument/didSave",
        &json!({ "textDocument": { "uri": uri(&file) } }),
    );
    assert_eq!(lsp.diagnostics(&uri(&file)), Vec::<Value>::new(), "{fixed}");

    // a binding the checker rejects gets no signature to insert
    let broken = format!("{fixed}\nlet broken x = x + \"a\"\n");
    lsp.notify("textDocument/didChange", &json!({ "textDocument": { "uri": uri(&file), "version": 3 }, "contentChanges": [{ "text": broken }] }));
    let reported = lsp.diagnostics(&uri(&file));
    lsp.notify(
        "textDocument/didSave",
        &json!({ "textDocument": { "uri": uri(&file) } }),
    );
    assert_eq!(lsp.diagnostics(&uri(&file)), reported);
    let t004 = reported
        .iter()
        .find(|d| d["code"] == "FLICK-T004")
        .expect("T004");
    let actions = lsp.request(
        "textDocument/codeAction",
        &json!({ "textDocument": doc, "range": t004["range"], "context": { "diagnostics": [t004] } }),
    );
    assert_eq!(actions["result"], json!([]), "{actions}");
    lsp.close();
}

#[test]
fn rec_quick_fix_and_diagnostics_update_on_change() {
    let text = "module App.Fib exposing (..)\n\nfib : Float -> Float\nlet rec fib n = if n < 2 then n else fib (n - 1) + fib (n - 2)\n";
    let dir = project(
        "lsp_rec_fix",
        &[("flick.toml", LIB), ("src/App/Fib.fl", text)],
    );
    let file = dir.join("src/App/Fib.fl");
    let doc = json!({ "uri": uri(&file) });
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": text } }));
    let reported = lsp.diagnostics(&uri(&file));
    let t149 = reported
        .iter()
        .find(|d| d["code"] == "FLICK-T149")
        .unwrap_or_else(|| panic!("{reported:?}"));
    let actions = lsp.request(
        "textDocument/codeAction",
        &json!({ "textDocument": doc, "range": t149["range"], "context": { "diagnostics": [t149] } }),
    );
    let edit = &actions["result"][0]["edit"]["changes"][uri(&file)][0];
    let mut fixed = text.to_owned();
    fixed.replace_range(
        offset(text, &edit["range"]["start"])..offset(text, &edit["range"]["end"]),
        edit["newText"].as_str().expect("text"),
    );
    assert_eq!(fixed, text.replace("let rec fib", "let fib"));

    // The incomplete edit reports an error, then the completed edit clears it.
    let typing = text.replace("fib (n - 2)", "fib (n -");
    lsp.notify("textDocument/didChange", &json!({ "textDocument": { "uri": uri(&file), "version": 2 }, "contentChanges": [{ "text": typing }] }));
    assert!(!lsp.diagnostics(&uri(&file)).is_empty());
    lsp.notify("textDocument/didChange", &json!({ "textDocument": { "uri": uri(&file), "version": 3 }, "contentChanges": [{ "text": fixed }] }));
    assert_eq!(lsp.diagnostics(&uri(&file)), Vec::<Value>::new());
    lsp.notify(
        "textDocument/didSave",
        &json!({ "textDocument": { "uri": uri(&file) } }),
    );
    assert_eq!(lsp.diagnostics(&uri(&file)), Vec::<Value>::new());
    lsp.close();
}

#[test]
fn misspelt_name_quick_fix_replaces_it() {
    let text = "module App.Typo exposing (..)\n\nlet total = 1\n\nlet more () = totl + 1\n";
    let dir = project(
        "lsp_typo_fix",
        &[("flick.toml", LIB), ("src/App/Typo.fl", text)],
    );
    let file = dir.join("src/App/Typo.fl");
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": text } }));
    let reported = lsp.diagnostics(&uri(&file));
    let t001 = reported
        .iter()
        .find(|d| d["code"] == "FLICK-T001")
        .unwrap_or_else(|| panic!("{reported:?}"));
    let actions = lsp.request(
        "textDocument/codeAction",
        &json!({ "textDocument": { "uri": uri(&file) }, "range": t001["range"], "context": { "diagnostics": [t001] } }),
    );
    let fix = &actions["result"][0];
    assert_eq!(fix["title"], "did you mean `total`?", "{actions}");
    let edit = &fix["edit"]["changes"][uri(&file)][0];
    assert_eq!(edit["newText"], "total");
    assert_eq!(edit["range"], t001["range"]);
    lsp.close();
}

#[test]
fn unused_import_is_greyed_out_and_removable() {
    let text = "module App.Tidy exposing (one)\n\nimport String\n\none : Float\nlet one = 1\n";
    let dir = project(
        "lsp_unused_import",
        &[("flick.toml", LIB), ("src/App/Tidy.fl", text)],
    );
    let file = dir.join("src/App/Tidy.fl");
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": text } }));
    let reported = lsp.diagnostics(&uri(&file));
    let r012 = reported
        .iter()
        .find(|d| d["code"] == "FLICK-R012")
        .unwrap_or_else(|| panic!("{reported:?}"));
    assert_eq!(r012["severity"], 2);
    assert_eq!(r012["tags"], json!([1]));
    let actions = lsp.request(
        "textDocument/codeAction",
        &json!({ "textDocument": { "uri": uri(&file) }, "range": r012["range"], "context": { "diagnostics": [r012] } }),
    );
    let fix = &actions["result"][0];
    assert_eq!(fix["title"], "remove the import", "{actions}");
    let edit = &fix["edit"]["changes"][uri(&file)][0];
    let (start, end) = (
        offset(text, &edit["range"]["start"]),
        offset(text, &edit["range"]["end"]),
    );
    let fixed = format!("{}{}", &text[..start], &text[end..]);
    assert_eq!(
        fixed,
        "module App.Tidy exposing (one)\n\n\none : Float\nlet one = 1\n"
    );
    lsp.close();
}

#[test]
fn redundant_annotation_quick_fix_removes_it() {
    let text =
        "module App.Kinds exposing (..)\n\ntype Kind = A | B\n\nlet kinds : List Kind = [A, B]\n";
    let dir = project(
        "lsp_redundant_annotation",
        &[("flick.toml", LIB), ("src/App/Kinds.fl", text)],
    );
    let file = dir.join("src/App/Kinds.fl");
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": text } }));
    let reported = lsp.diagnostics(&uri(&file));
    let t021 = reported
        .iter()
        .find(|d| d["code"] == "FLICK-T021")
        .unwrap_or_else(|| panic!("{reported:?}"));
    let actions = lsp.request(
        "textDocument/codeAction",
        &json!({ "textDocument": { "uri": uri(&file) }, "range": t021["range"], "context": { "diagnostics": [t021] } }),
    );
    let fix = &actions["result"][0];
    assert_eq!(fix["title"], "remove the annotation", "{actions}");
    let edit = &fix["edit"]["changes"][uri(&file)][0];
    let (start, end) = (
        offset(text, &edit["range"]["start"]),
        offset(text, &edit["range"]["end"]),
    );
    let fixed = format!(
        "{}{}{}",
        &text[..start],
        edit["newText"].as_str().expect("text"),
        &text[end..]
    );
    assert!(fixed.contains("\nlet kinds = [A, B]\n"), "{fixed}");
    lsp.close();
}

/// A `let mut` a `task` reads offers its rewrite into a `Ref`; the fix that
/// annotates a callback taken for a pure function is offered, not preferred.
#[test]
fn a_captured_variable_offers_a_ref_and_an_unsafe_fix_is_not_preferred() {
    let initial = "module App.Main exposing (run, apply)\n\nrun : Unit ->{} Int\nlet run () =\n  let mut count = 1\n  count = count + 1\n  let later = task { count }\n  await later\n\nservice Log =\n  info : String ->{} Unit\n\nsay : Unit ->{Log} Unit\nlet say () = Log.info \"hi\"\n\napply : Unit ->{Log} Unit\nlet apply () =\n  let run = fun h -> h ()\n  run say\n";
    let dir = project(
        "lsp_unsafe_actions",
        &[("flick.toml", LIB), ("src/App/Main.fl", initial)],
    );
    let file = dir.join("src/App/Main.fl");
    let document = json!({ "uri": uri(&file) });
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri(&file), "languageId": "flick", "version": 1, "text": initial } }));
    let diagnostics = lsp.diagnostics(&uri(&file));
    let mut actions = |code: &str| {
        let diagnostic = diagnostics
            .iter()
            .find(|d| d["code"] == code)
            .unwrap_or_else(|| panic!("missing {code}: {diagnostics:?}"));
        let reply = lsp.request(
            "textDocument/codeAction",
            &json!({
                "textDocument": document,
                "range": diagnostic["range"],
                "context": { "diagnostics": [diagnostic] },
            }),
        );
        reply["result"].as_array().expect("actions").clone()
    };
    let captured = actions("FLICK-G005");
    assert!(
        captured
            .iter()
            .any(|a| a["title"] == "keep `count` in a `Ref`"),
        "{captured:?}"
    );
    let callback = actions("FLICK-T003");
    let annotate = callback
        .iter()
        .find(|a| {
            a["title"]
                .as_str()
                .is_some_and(|t| t.starts_with("annotate `h`"))
        })
        .unwrap_or_else(|| panic!("missing annotate: {callback:?}"));
    assert_eq!(annotate["isPreferred"], false, "{annotate:?}");
    lsp.close();
}

/// Every mismatch points to the applied callback, and applying its edit
/// repairs the document through the same server session.
#[test]
fn a_callback_fix_annotates_the_function_applied() {
    let text = "module App.Main exposing (apply)

service Log =
  info : String ->{} Bool

say : Unit ->{Log} Bool
let say () = Log.info \"hi\"

apply : Unit ->{Log} Unit
let apply () =
  let call = fun f -> if f () then ()
  let apply_it () = (fun h -> if h () then ())
  call (fun () -> true)
  apply_it () say
  apply_it () say
";
    // the parameters the fix annotates are the subject: T097 would drop them
    let manifest = format!("{LIB}\n[lint]\nshort-functions = \"off\"\n");
    let dir = project(
        "lsp_callback_applied",
        &[("flick.toml", manifest.as_str()), ("src/App/Main.fl", text)],
    );
    let file = dir.join("src/App/Main.fl");
    let uri = uri(&file);
    let mut lsp = Lsp::start(&dir);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": uri, "languageId": "flick", "version": 1, "text": text } }));
    let diagnostics = lsp.diagnostics(&uri);
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    let mut fixed = text.to_owned();
    for diagnostic in diagnostics {
        assert_eq!(diagnostic["code"], "FLICK-T003", "{diagnostic}");
        let actions = lsp.request(
            "textDocument/codeAction",
            &json!({ "textDocument": { "uri": uri }, "range": diagnostic["range"], "context": { "diagnostics": [diagnostic] } }),
        );
        let annotations: Vec<_> = actions["result"]
            .as_array()
            .expect("actions")
            .iter()
            .filter(|a| {
                a["title"]
                    .as_str()
                    .is_some_and(|t| t.starts_with("annotate "))
            })
            .collect();
        let [fix] = &annotations[..] else {
            panic!("{actions}");
        };
        assert_eq!(
            fix["title"], "annotate `h` with the runtime function it is given",
            "{actions}"
        );
        let edits = fix["edit"]["changes"][&uri].as_array().expect("edits");
        let [edit] = &edits[..] else {
            panic!("{edits:?}");
        };
        let start = offset(text, &edit["range"]["start"]);
        let end = offset(text, &edit["range"]["end"]);
        fixed = text.to_owned();
        fixed.replace_range(start..end, edit["newText"].as_str().expect("text"));
        assert_eq!(
            fixed,
            text.replace("fun h ->", "fun (h : Unit ->{Log} Bool) ->")
        );
    }
    lsp.notify("textDocument/didChange", &json!({ "textDocument": { "uri": uri, "version": 2 }, "contentChanges": [{ "text": fixed }] }));
    let diagnostics = lsp.diagnostics(&uri);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    lsp.close();
}
