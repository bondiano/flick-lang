use std::fs;

use super::*;

fn code_actions_range(
    server: &mut Server,
    path: &Path,
    start: (u32, u32),
    end: (u32, u32),
) -> Value {
    server
        .request(
            "textDocument/codeAction",
            &json!({
                "textDocument": { "uri": protocol::uri_of(path) },
                "range": {
                    "start": { "line": start.0, "character": start.1 },
                    "end": { "line": end.0, "character": end.1 }
                },
                "context": { "diagnostics": [] }
            }),
        )
        .expect("codeAction response")
}

fn find_action<'a>(actions: &'a Value, prefix: &str) -> Option<&'a Value> {
    actions
        .as_array()
        .expect("codeAction array")
        .iter()
        .find(|a| a["title"].as_str().is_some_and(|t| t.starts_with(prefix)))
}

fn byte_offset(text: &str, line: u32, character: u32) -> usize {
    let mut idx = 0usize;
    for (cur_line, chunk) in text.split_inclusive('\n').enumerate() {
        if u32::try_from(cur_line).expect("u32") == line {
            let mut utf16 = 0u32;
            for (rel, ch) in chunk.char_indices() {
                if utf16 == character {
                    return idx + rel;
                }
                utf16 += u32::try_from(ch.len_utf16()).expect("u32");
            }
            return idx + chunk.len();
        }
        idx += chunk.len();
    }
    text.len()
}

fn apply_lsp_action(text: &str, path: &Path, action: &Value) -> String {
    let uri = protocol::uri_of(path);
    let edits = action["edit"]["changes"][&uri]
        .as_array()
        .expect("workspace edit changes for file");
    let mut ranges: Vec<(usize, usize, &str)> = edits
        .iter()
        .map(|e| {
            let s = byte_offset(
                text,
                u32::try_from(e["range"]["start"]["line"].as_u64().expect("start line"))
                    .expect("u32"),
                u32::try_from(
                    e["range"]["start"]["character"]
                        .as_u64()
                        .expect("start char"),
                )
                .expect("u32"),
            );
            let end = byte_offset(
                text,
                u32::try_from(e["range"]["end"]["line"].as_u64().expect("end line")).expect("u32"),
                u32::try_from(e["range"]["end"]["character"].as_u64().expect("end char"))
                    .expect("u32"),
            );
            (s, end, e["newText"].as_str().expect("newText"))
        })
        .collect();
    ranges.sort_by_key(|(s, _, _)| *s);
    let mut out = text.to_owned();
    for (s, end, new_text) in ranges.into_iter().rev() {
        out.replace_range(s..end, new_text);
    }
    out
}

fn assert_edited_checks_clean(server: &mut Server, written: &Written, path: &Path, edited: &str) {
    assert_edited_checks_clean_but(server, written, path, edited, &[]);
}

/// [`assert_edited_checks_clean`], allowing the errors coded `allowed`.
fn assert_edited_checks_clean_but(
    server: &mut Server,
    written: &Written,
    path: &Path,
    edited: &str,
    allowed: &[&str],
) {
    written.0.lock().expect("not poisoned").clear();
    server.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": protocol::uri_of(path), "version": 2 },
            "contentChanges": [{ "text": edited }]
        }),
    );
    settle(server);
    let out = written.0.lock().expect("not poisoned").clone();
    let mut input = out.as_slice();
    let mut published = false;
    let mut errors = Vec::new();
    while let Some(message) = protocol::read(&mut input).expect("a message") {
        if message["method"] == "textDocument/publishDiagnostics" {
            published = true;
            let diagnostics = message["params"]["diagnostics"].as_array();
            errors.extend(
                (diagnostics.into_iter().flatten())
                    .filter(|d| d["severity"] == 1 && !allowed.iter().any(|c| d["code"] == *c))
                    .cloned(),
            );
        }
    }
    assert!(published, "expected diagnostics after edit");
    assert!(
        errors.is_empty(),
        "edited document must have no errors: {errors:?}\n--- source ---\n{edited}"
    );
}

#[test]
fn projection_action_uses_utf16_and_refreshes_after_the_edit() {
    let written = Written::default();
    let mut server = server(Box::new(written.clone()));
    let path = env::temp_dir()
        .join(format!("flick-lsp-projection-{}", process::id()))
        .join("Projection.fl");
    let prefix = r#"let contacts users = ("Почта 📬", List.map "#;
    let lambda = r"(\u -> { id = u.id; email = u.email })";
    let source = format!(
        "module Projection exposing (contacts)
import List
type alias User = {{ id : Int; email : String; active : Bool }}
contacts : List User -> (String, List {{ id : Int; email : String }})
{prefix}{lambda} users)
"
    );
    server.notify("textDocument/didOpen", &opened(&path, &source));
    settle(&mut server);
    let cursor = (
        4,
        u32::try_from(prefix.encode_utf16().count()).expect("short line") + 3,
    );
    let actions = code_actions_range(&mut server, &path, cursor, cursor);
    let action = find_action(&actions, "use the projection").unwrap_or_else(|| panic!("{actions}"));
    let edited = apply_lsp_action(&source, &path, action);
    assert_eq!(edited, source.replace(lambda, ".{ id; email }"));
    assert_edited_checks_clean(&mut server, &written, &path, &edited);
    let actions = code_actions_range(&mut server, &path, cursor, cursor);
    assert!(find_action(&actions, "use the projection").is_none());
    assert!(find_action(&actions, "write `.{ id; email }` as a function").is_some());
    server.notify(
        "textDocument/didClose",
        &json!({
            "textDocument": { "uri": protocol::uri_of(&path) }
        }),
    );
}

#[test]
fn lsp_inline_refuses_parameter_capture_and_allows_unshadowed_control() {
    let written = Written::default();
    let mut server = server(Box::new(written.clone()));
    let dir = env::temp_dir().join(format!("flick-lsp-lexical-inline-{}", process::id()));

    // Exact #1214 case 1: `x = 1`, `saved = x`, `let f x = saved + x`.
    let capture_path = dir.join("Capture.fl");
    let capture_src = "\
module Capture exposing (answer)

answer : Unit -> Int
let answer () =
  let x = 1
  let saved = x
  let f x = saved + x
  f 20
";
    server.notify("textDocument/didOpen", &opened(&capture_path, capture_src));
    settle(&mut server);
    let actions = code_actions_range(&mut server, &capture_path, (5, 6), (5, 6));
    assert!(
        find_action(&actions, "inline `saved`").is_none(),
        "must not offer `inline saved` when `x` is captured by `let f x`: {actions}"
    );

    // Positive control: `let f y = saved + y` does not capture `x`.
    let safe_path = dir.join("Safe.fl");
    let safe_src = "\
module Safe exposing (answer)

answer : Unit -> Int
let answer () =
  let x = 1
  let saved = x
  let f y = saved + y
  f 20
";
    server.notify("textDocument/didOpen", &opened(&safe_path, safe_src));
    settle(&mut server);
    let actions = code_actions_range(&mut server, &safe_path, (5, 6), (5, 6));
    let inline = find_action(&actions, "inline `saved`").expect("unshadowed inline offered");
    let edited = apply_lsp_action(safe_src, &safe_path, inline);
    assert!(edited.contains("let f y = x + y"), "{edited}");
    assert!(!edited.contains("let saved"), "{edited}");
    // the parameter `y` mirrors the shadowing `x` above: T097 would drop it
    assert_edited_checks_clean_but(&mut server, &written, &safe_path, &edited, &["FLICK-T097"]);
}

#[test]
fn lsp_extract_avoids_module_level_value_shadowing_and_preserves_clean_default() {
    let written = Written::default();
    let mut server = server(Box::new(written.clone()));
    let dir = env::temp_dir().join(format!("flick-lsp-lexical-extract-{}", process::id()));

    // Exact #1214 case 2: module-level `value = 20`, extract `1 + 2` in `value + (1 + 2)`.
    let shadow_path = dir.join("ExtractShadow.fl");
    let shadow_src = "\
module ExtractShadow exposing (answer)

value : Int
let value = 20

answer : Unit -> Int
let answer () =
  value + (1 + 2)
";
    server.notify("textDocument/didOpen", &opened(&shadow_path, shadow_src));
    settle(&mut server);
    let actions = code_actions_range(&mut server, &shadow_path, (7, 11), (7, 16));
    let extract = find_action(&actions, "extract `").expect("extract action offered");
    assert_ne!(
        extract["title"].as_str(),
        Some("extract `value`"),
        "must not pick `value` when module-level `value` exists: {actions}"
    );
    let edited = apply_lsp_action(shadow_src, &shadow_path, extract);
    assert!(edited.contains("let value2 = 1 + 2"), "{edited}");
    assert!(edited.contains("value + value2"), "{edited}");
    assert_edited_checks_clean(&mut server, &written, &shadow_path, &edited);

    // Positive control: when `value` is not in scope, extract picks `value`.
    let clean_path = dir.join("ExtractClean.fl");
    let clean_src = "\
module ExtractClean exposing (answer)

answer : Unit -> Int
let answer () =
  20 + (1 + 2)
";
    server.notify("textDocument/didOpen", &opened(&clean_path, clean_src));
    settle(&mut server);
    let actions = code_actions_range(&mut server, &clean_path, (4, 8), (4, 13));
    let extract = find_action(&actions, "extract `value`").expect("default extract `value`");
    let edited = apply_lsp_action(clean_src, &clean_path, extract);
    assert!(edited.contains("let value = 1 + 2"), "{edited}");
    assert!(edited.contains("20 + value"), "{edited}");
    assert_edited_checks_clean(&mut server, &written, &clean_path, &edited);
}

#[test]
fn lsp_drop_qualifier_refuses_local_shadow_and_allows_unambiguous_control() {
    let written = Written::default();
    let mut server = server(Box::new(written.clone()));
    let dir = env::temp_dir().join(format!("flick-lsp-lexical-qualify-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("created");
    fs::write(
        dir.join(project::CONFIG_FILE),
        "schema-version = 1\n\n[project]\nkind = \"lib\"\nsource-dir = \".\"\n",
    )
    .expect("manifest");
    let helper_src = "\
module Helper exposing (number)

number : Int
let number = 40
";
    fs::write(dir.join("Helper.fl"), helper_src).expect("Helper.fl");

    // Exact #1214 case 3: local `number = 1`, `number + Helper.number`.
    let shadow_path = dir.join("Shadow.fl");
    let shadow_src = "\
module Shadow exposing (answer)

import Helper

answer : Unit -> Int
let answer () =
  let number = 1
  number + Helper.number
";
    fs::write(&shadow_path, shadow_src).expect("Shadow.fl");
    server.notify("textDocument/didOpen", &opened(&shadow_path, shadow_src));
    settle(&mut server);
    let actions = code_actions_range(&mut server, &shadow_path, (7, 18), (7, 18));
    assert!(
        find_action(&actions, "import `number`").is_none()
            && find_action(&actions, "drop the `Helper.`").is_none(),
        "must not offer drop-qualifier when local `number` shadows it: {actions}"
    );

    // Positive control: local `base = 1`, `base + Helper.number` drops cleanly.
    let clean_path = dir.join("Clean.fl");
    let clean_src = "\
module Clean exposing (answer)

import Helper

answer : Unit -> Int
let answer () =
  let base = 1
  base + Helper.number
";
    fs::write(&clean_path, clean_src).expect("Clean.fl");
    server.notify("textDocument/didOpen", &opened(&clean_path, clean_src));
    settle(&mut server);
    let actions = code_actions_range(&mut server, &clean_path, (7, 16), (7, 16));
    let drop = find_action(&actions, "import `number`").expect("unambiguous drop-qualifier");
    let edited = apply_lsp_action(clean_src, &clean_path, drop);
    assert!(
        edited.contains("import Helper exposing (number)"),
        "{edited}"
    );
    assert!(edited.contains("base + number"), "{edited}");
    assert_edited_checks_clean(&mut server, &written, &clean_path, &edited);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn extract_record_respects_utf16_ranges_and_rechecks_the_changed_document() {
    let written = Written::default();
    let mut server = server(Box::new(written.clone()));
    let path = env::temp_dir()
        .join(format!("flick-lsp-extract-record-{}", process::id()))
        .join("Post.fl");
    let prefix = "type alias Post = { /* 📚 */ title : String; ";
    let fields = "author_name : String; author_url : String";
    let source = format!("module Post exposing (Post)\n\n{prefix}{fields} }}\n");
    server.notify("textDocument/didOpen", &opened(&path, &source));
    settle(&mut server);
    let start = u32::try_from(prefix.encode_utf16().count()).expect("short line");
    let end = start + u32::try_from(fields.len()).expect("ASCII fields");
    let actions = code_actions_range(&mut server, &path, (2, start), (2, end));
    let action =
        find_action(&actions, "extract record `Author`").unwrap_or_else(|| panic!("{actions}"));
    assert_eq!(action["kind"], "refactor.extract");
    let edited = apply_lsp_action(&source, &path, action);
    assert_eq!(
        edited,
        format!(
            "module Post exposing (Post)\n\n{prefix}author : Author }}\n\ntype alias Author = {{ name : String; url : String }}\n"
        )
    );
    assert_edited_checks_clean(&mut server, &written, &path, &edited);
    let actions = code_actions_range(&mut server, &path, (2, start), (2, end));
    assert!(find_action(&actions, "extract record").is_none());
    server.notify(
        "textDocument/didClose",
        &json!({ "textDocument": { "uri": protocol::uri_of(&path) } }),
    );
}
