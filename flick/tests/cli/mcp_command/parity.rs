//! The answers are the language server's, in other coordinates.

use super::super::lsp_command::Lsp;
use super::*;

/// Characters of one, two and four bytes, of one and two UTF-16 units.
const SONGS: &str = "module App.Songs exposing (sing)

/// Поёт 𝄞.
let voice name = \"𝄞π\" ++ name

sing : String -> String
let sing name = \"𝄞π\" ++ voice name ++ voice \"ё\"

let unused n = voice
";

/// The byte offset and the character column of an LSP position.
fn from_utf16(text: &str, position: &Value) -> (usize, usize) {
    let number = |field: &str| usize::try_from(position[field].as_u64().expect("n")).expect("n");
    let start = (text.split_inclusive('\n').take(number("line")))
        .map(str::len)
        .sum::<usize>();
    let units = number("character");
    let mut seen = 0;
    let before = text[start..].chars().take_while(|c| {
        seen += c.len_utf16();
        seen <= units
    });
    let before: String = before.collect();
    (start + before.len(), before.chars().count() + 1)
}

/// An LSP range of `SONGS` as an answer gives it.
fn place(path: &str, range: &Value) -> Value {
    let (start, column) = from_utf16(SONGS, &range["start"]);
    let (end, _) = from_utf16(SONGS, &range["end"]);
    let line = range["start"]["line"].as_u64().expect("line") + 1;
    json!({ "path": path, "range": { "start": start, "end": end }, "line": line, "column": column })
}

#[test]
fn answers_are_those_of_the_language_server() {
    const PATH: &str = "src/App/Songs.fl";
    let dir = project("mcp_parity");
    fs::write(dir.join(PATH), SONGS).expect("source");
    let uri = format!("file://{}", dir.join(PATH).display());
    let mut lsp = Lsp::start(&dir);
    let open = json!({ "textDocument": { "uri": uri, "languageId": "flick", "version": 1, "text": SONGS } });
    lsp.notify("textDocument/didOpen", &open);
    let published = lsp.diagnostics(&uri);
    let mut mcp = Mcp::start(&dir);

    // the last use on a line after characters outside the first plane
    let used = SONGS.rfind("voice \"").expect("used");
    let line = SONGS[..used].rfind('\n').expect("a line") + 1;
    let units = SONGS[line..used].encode_utf16().count();
    let row = SONGS[..used].matches('\n').count();
    let column = SONGS[line..used].chars().count() + 1;
    assert_ne!((units + 1, used - line + 1), (column, column));
    let mut ask = |tool: &str, method: &str, extra: usize| {
        let request = json!({ "textDocument": { "uri": uri },
            "position": { "line": row, "character": units + extra },
            "context": { "includeDeclaration": true } });
        let direct = lsp.request(method, &request)["result"].take();
        let target = json!({ "path": PATH, "line": row + 1, "column": column + extra });
        (mcp.ask(tool, &target), direct)
    };

    let (hover, direct) = ask("flick_hover", "textDocument/hover", 0);
    assert_eq!(hover["markdown"], direct["contents"]["value"]);
    assert_eq!(hover["place"], place(PATH, &direct["range"]));
    let range = &hover["place"]["range"];
    let byte = |end: &str| usize::try_from(range[end].as_u64().expect("offset")).expect("small");
    assert_eq!(&SONGS[byte("start")..byte("end")], "voice");

    let (definition, direct) = ask("flick_definition", "textDocument/definition", 0);
    let expected = json!({ "module": "App.Songs", "place": place(PATH, &direct["range"]) });
    assert_eq!(definition["definitions"], json!([expected]));

    let (references, direct) = ask("flick_references", "textDocument/references", 0);
    let mut expected: Vec<Value> = (direct.as_array().expect("references").iter())
        .map(|location| place(PATH, &location["range"]))
        .collect();
    expected.sort_by_key(|place| place["range"]["start"].as_u64());
    assert_eq!(expected.len(), 4);
    assert_eq!(references["references"], json!(expected));

    // inside the argument of the call
    let (signature, direct) = ask("flick_signature", "textDocument/signatureHelp", 7);
    assert_eq!(signature["signature"], direct["signatures"][0]["label"]);
    assert_eq!(signature["parameters"], json!(["String"]));
    assert_eq!(signature["active-parameter"], direct["activeParameter"]);

    let request = json!({ "textDocument": { "uri": uri } });
    let direct = lsp.request("textDocument/documentSymbol", &request)["result"].take();
    let symbols = mcp.ask("flick_symbols", &json!({ "path": PATH }));
    let expected: Vec<Value> = (direct.as_array().expect("symbols").iter())
        .map(|symbol| {
            json!({ "module": "App.Songs", "name": symbol["name"], "kind": "value",
                "place": place(PATH, &symbol["selectionRange"]) })
        })
        .collect();
    assert_eq!(symbols["symbols"], json!(expected));

    let answered = mcp.ask("flick_diagnostics", &json!({ "path": PATH }));
    let answered = answered["diagnostics"].as_array().expect("diagnostics");
    assert!(!answered.is_empty());
    let mut answered: Vec<Value> = (answered.iter())
        .map(|d| json!([d["code"], d["path"], d["range"], d["line"], d["column"]]))
        .collect();
    let mut expected: Vec<Value> = (published.iter())
        .map(|d| {
            let place = place(PATH, &d["range"]);
            json!([
                d["code"],
                PATH,
                place["range"],
                place["line"],
                place["column"]
            ])
        })
        .collect();
    answered.sort_by_key(Value::to_string);
    expected.sort_by_key(Value::to_string);
    assert_eq!(answered, expected);

    // proposals with their edits, none of them made
    let (row, column) = position(SONGS, "unused");
    let request = json!({ "textDocument": { "uri": uri },
        "range": { "start": { "line": row - 1, "character": column - 1 },
                   "end": { "line": row - 1, "character": column - 1 } },
        "context": { "diagnostics": [], "triggerKind": 2 } });
    let direct = lsp.request("textDocument/codeAction", &request)["result"].take();
    let target = json!({ "path": PATH, "line": row, "column": column });
    let actions = mcp.ask("flick_code_actions", &target);
    let titles = |actions: &Value| -> Vec<Value> {
        let actions = actions.as_array().expect("actions").iter();
        actions.map(|action| action["title"].clone()).collect()
    };
    assert_eq!(titles(&actions["actions"]), titles(&direct));
    let edit = &actions["actions"][0]["edits"][0];
    assert_eq!(edit["path"], PATH, "{actions:#}");
    assert!(edit["replacement"].is_string() && edit["range"].is_object());
    lsp.close();
    mcp.close();
    assert_eq!(fs::read_to_string(dir.join(PATH)).expect("source"), SONGS);
}

#[test]
fn a_built_in_module_has_no_place() {
    let dir = project("mcp_builtin");
    let mut mcp = Mcp::start(&dir);
    let map = at(&dir, CHECKOUT, "map .email");
    let found = mcp.ask("flick_definition", &map);
    let module = found["definitions"][0]["module"].as_str().expect("module");
    assert!(module.starts_with("List"), "{module}");
    assert_eq!(found["definitions"][0]["place"], Value::Null);
    mcp.close();
}
