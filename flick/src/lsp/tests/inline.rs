use super::*;

fn code_actions_at(server: &mut Server, path: &Path, line: u32, character: u32) -> String {
    server
        .request(
            "textDocument/codeAction",
            &json!({
                "textDocument": { "uri": protocol::uri_of(path) },
                "range": {
                    "start": { "line": line, "character": character },
                    "end": { "line": line, "character": character }
                },
                "context": { "diagnostics": [] }
            }),
        )
        .expect("codeAction response")
        .to_string()
}

#[test]
fn inline_code_action_refuses_ref_get_and_alias_but_allows_pure_initializer() {
    let written = Written::default();
    let mut server = server(Box::new(written));
    let dir = env::temp_dir().join(format!("flick-lsp-inline-{}", process::id()));

    // 1. Direct `Ref.get r` across `Ref.set r 9`: must NOT offer `inline `saved``.
    let direct_path = dir.join("Direct.fl");
    let direct_src = "\
module Direct exposing (answer)

answer : Unit ->{} Int
let answer () =
  let r = Ref.make 1
  let saved = Ref.get r
  Ref.set r 9
  saved
";
    server.notify("textDocument/didOpen", &opened(&direct_path, direct_src));
    settle(&mut server);
    let direct_actions = code_actions_at(&mut server, &direct_path, 5, 6);
    assert!(
        !direct_actions.contains("inline `saved`"),
        "must not offer `inline saved` for `Ref.get r`: {direct_actions}"
    );

    // 2. Alias of `Ref.get`: must NOT offer `inline `saved``.
    let alias_path = dir.join("Alias.fl");
    let alias_src = "\
module Alias exposing (answer)

answer : Unit ->{} Int
let answer () =
  let r = Ref.make 1
  let read = Ref.get
  let saved = read r
  Ref.set r 9
  saved
";
    server.notify("textDocument/didOpen", &opened(&alias_path, alias_src));
    settle(&mut server);
    let alias_actions = code_actions_at(&mut server, &alias_path, 6, 6);
    assert!(
        !alias_actions.contains("inline `saved`"),
        "must not offer `inline saved` for alias of `Ref.get`: {alias_actions}"
    );

    // 3. Positive control: pure initializer immediately used once MUST offer `inline `saved``.
    let pure_path = dir.join("Pure.fl");
    let pure_src = "\
module Pure exposing (answer)

answer : Int -> Int
let answer n =
  let saved = n + 1
  saved * 2
";
    server.notify("textDocument/didOpen", &opened(&pure_path, pure_src));
    settle(&mut server);
    let pure_actions = code_actions_at(&mut server, &pure_path, 4, 6);
    assert!(
        pure_actions.contains("inline `saved`"),
        "expected `inline saved` for pure initializer: {pure_actions}"
    );
}
