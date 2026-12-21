use super::*;

const SOURCE: &str = r#"module App.Main exposing (render)

render : Option String -> String
let render item = "𝄞" ++ (fun value ->
  match value with
  | Some name when name == "" -> "blank"
  | Some name -> name
  | None -> "empty"
) item
"#;

fn open_source(lsp: &mut Lsp, file: &str, text: &str) {
    lsp.notify(
        "textDocument/didOpen",
        &json!({ "textDocument": {
            "uri": file, "languageId": "flick", "version": 1, "text": text
        } }),
    );
}

fn check_project(dir: &Path) {
    let check = flick_in(dir, &["check", "--warnings-as-errors", "--offline"]);
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
}

fn clause_action(lsp: &mut Lsp, file: &str, text: &str, needle: &str) -> Option<Value> {
    let cursor = at(text, needle);
    let reply = lsp.request(
        "textDocument/codeAction",
        &json!({
            "textDocument": { "uri": file }, "range": { "start": cursor, "end": cursor },
            "context": { "diagnostics": [], "only": ["refactor.rewrite"] }
        }),
    );
    reply["result"]
        .as_array()
        .expect("actions")
        .iter()
        .find(|a| a["title"] == "Convert match to function clauses")
        .cloned()
}

fn apply_action(text: &str, file: &str, action: &Value) -> String {
    let mut edits: Vec<_> = action["edit"]["changes"][file]
        .as_array()
        .expect("edits")
        .iter()
        .map(|edit| {
            let range = &edit["range"];
            (
                byte_offset(text, &range["start"]),
                byte_offset(text, &range["end"]),
                edit["newText"].as_str().expect("replacement"),
            )
        })
        .collect();
    edits.sort_by_key(|&(start, _, _)| start);
    let mut rewritten = text.to_owned();
    for (start, end, replacement) in edits.into_iter().rev() {
        rewritten.replace_range(start..end, replacement);
    }
    rewritten
}

#[test]
fn match_to_function_clauses_uses_the_open_buffer_and_utf16_edits() {
    let saved = SOURCE.replace("match value with", "let saved = value\n  match saved with");
    let dir = project(
        "lsp_match_to_clauses",
        &[("flick.toml", LIB), ("src/App/Main.fl", &saved)],
    );
    let file = uri(&dir.join("src/App/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &file, &saved);
    assert!(clause_action(&mut lsp, &file, &saved, "match saved").is_none());
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": file, "version": 2 }, "contentChanges": [{ "text": SOURCE }]
        }),
    );
    let action = clause_action(&mut lsp, &file, SOURCE, "fun value").expect("clause refactor");
    assert_eq!(action["kind"], "refactor.rewrite");
    let rewritten = apply_action(SOURCE, &file, &action);
    assert!(rewritten.contains(r#""𝄞" ++ (fun"#), "{rewritten}");
    assert!(
        rewritten.contains(r#"| Some name when name == "" -> "blank""#),
        "{rewritten}"
    );
    assert!(!rewritten.contains("match value"), "{rewritten}");
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": file, "version": 3 }, "contentChanges": [{ "text": rewritten }]
        }),
    );
    assert!(clause_action(&mut lsp, &file, &rewritten, "fun").is_none());
    fs::write(dir.join("src/App/Main.fl"), rewritten).expect("save the workspace edit");
    lsp.notify(
        "textDocument/didClose",
        &json!({ "textDocument": { "uri": file } }),
    );
    lsp.close();
    check_project(&dir);
}

#[test]
fn match_to_function_clauses_checks_effects_inside_a_plugin_guard() {
    let source = r#"module App.Main exposing (main, plain)

import Host
import Platform
import Ui exposing (plugin ui)

log : Int ->{Host.Console} String
let log n =
  Platform.stdout_line (show n)
  "seen"

accept : a -> Bool
let accept _ = true

pick : Option Int ->{Host.Console} Int
let pick opt =
  match opt with
  | Some n when accept (ui { text (log n) }) -> 1
  | _ -> 0

plain : Option Int -> Int
let plain opt =
  match opt with
  | Some n when accept (ui { text (show n) }) -> n
  | _ -> 0

main : Unit ->{Host.Console} Unit
let main () =
  let _view = ui { text (show ((match _ with | Some n when accept (log n) -> n | _ -> 0) (Some 8))) }
  Platform.stdout_line (show (pick (Some 8)))
"#;
    let dir = project(
        "lsp_match_clause_guard_expansion",
        &[("flick.toml", common::APP), ("src/App/Main.fl", source)],
    );
    check_project(&dir);
    let file = uri(&dir.join("src/App/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &file, source);
    assert!(clause_action(&mut lsp, &file, source, "plain opt").is_some());
    assert!(clause_action(&mut lsp, &file, source, "pick opt").is_none());
    assert!(clause_action(&mut lsp, &file, source, "match _ with").is_none());
    lsp.close();
}

#[test]
fn match_to_function_clauses_preserves_polymorphism_in_the_expanded_project() {
    let source = r#"module App.Main exposing (main)

import Host
import Platform
import Ui exposing (plugin ui)

type alias Data = { label : String }
  deriving Schema

sink : a -> Int
let sink _ = 5

pick_body : (forall a. a -> a) -> Option Int -> Int
let pick_body transform opt =
  match opt with
  | Some n -> sink (ui { text (if transform true then show (transform n) else "unused") })
  | None -> 0

pick_schema : (forall a. a -> a) -> Option Int -> Int
let pick_schema transform opt =
  match opt with
  | Some n -> if transform true then sink (transform Data.schema) else n
  | None -> 0

apply : ((forall a. a -> a) -> Option Int -> Int) -> Int
let apply f = f identity (Some 8)

main : Unit ->{Host.Console} Unit
let main () =
  let _view = ui { text (show (apply (match _2 with | Some n -> if _1 true then _1 n else 1 | None -> 0))) }
  Platform.stdout_line (show (pick_body identity (Some (pick_schema identity (Some 8)))))
"#;
    let dir = project(
        "lsp_match_clause_polymorphic_expansion",
        &[("flick.toml", common::APP), ("src/App/Main.fl", source)],
    );
    check_project(&dir);
    let path = dir.join("src/App/Main.fl");
    let file = uri(&path);
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &file, source);
    let mut edited = source.to_owned();
    for (version, name) in [(2, "pick_body"), (3, "pick_schema")] {
        let needle = format!("{name} transform opt");
        let action = clause_action(&mut lsp, &file, &edited, &needle)
            .expect("a clause rewrite retaining the polymorphic parameter");
        edited = apply_action(&edited, &file, &action);
        assert!(
            edited.contains(&format!("let {name} transform = fun")),
            "{edited}"
        );
        lsp.notify(
            "textDocument/didChange",
            &json!({ "textDocument": { "uri": file, "version": version }, "contentChanges": [{ "text": edited }] }),
        );
    }
    // The section takes its higher-rank parameter type from the surrounding UI block.
    if let Some(action) = clause_action(&mut lsp, &file, &edited, "match _2 with") {
        edited = apply_action(&edited, &file, &action);
    }
    lsp.close();
    fs::write(path, edited).expect("save the workspace edits");
    check_project(&dir);
}
