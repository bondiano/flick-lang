//! Mutable storage over the protocol: hover shows the mode of an imported
//! field and the effect of an imported helper, follows an edit of the module
//! that declares them, and a refused write leads to the declaration.

use super::*;

const STORE: &str = "module App.Store exposing (..)

// 🦔
type alias Counter = { id : Int; mut count : Int }

bump : Local s Counter ->{mut s} Unit
let bump c = c.count = c.count + 1
";

const MAIN: &str = "module App.Main exposing (..)

import App.Store exposing (Counter)

read : Counter ->{State} (String, Int)
let read c = (\"Привет 🎉\", c.count)

twice : Int -> Int
let twice n = mut {
  let c : Local s Counter = { id = 1; count = n }
  App.Store.bump c
  c.count
}
";

fn hover_at(lsp: &mut Lsp, file: &Path, text: &str, needle: &str) -> Value {
    let at = text.find(needle).expect("the needle") + needle.len() - 1;
    let hover = lsp.request(
        "textDocument/hover",
        &json!({ "textDocument": { "uri": uri(file) }, "position": position(text, at) }),
    );
    hover["result"].clone()
}

fn change(lsp: &mut Lsp, file: &Path, version: u32, text: &str) {
    lsp.notify(
        "textDocument/didChange",
        &json!({
            "textDocument": { "uri": uri(file), "version": version },
            "contentChanges": [{ "text": text }]
        }),
    );
}

#[test]
fn storage_hover_and_refusals_follow_the_declaring_module() {
    let dir = project(
        "lsp_storage_modes",
        &[
            ("flick.toml", LIB),
            ("src/App/Store.fl", STORE),
            ("src/App/Main.fl", MAIN),
        ],
    );
    let (store, main) = (dir.join("src/App/Store.fl"), dir.join("src/App/Main.fl"));
    let mut lsp = Lsp::start(&dir);
    for (file, text) in [(&store, STORE), (&main, MAIN)] {
        open_source(&mut lsp, &uri(file), text);
    }
    let count = MAIN.find("c.count").expect("the read") + 2;
    let field = hover_at(&mut lsp, &main, MAIN, "\", c.count");
    assert_eq!(
        field["contents"]["value"],
        "```flick\nmut count : Int\n```\n\nfield of `Counter` from `App.Store`"
    );
    assert_eq!(
        field["range"],
        json!({ "start": position(MAIN, count), "end": position(MAIN, count + 5) })
    );
    let helper = hover_at(&mut lsp, &main, MAIN, "App.Store.bump");
    assert_eq!(
        helper["contents"]["value"],
        "```flick\nbump : Local s Counter ->{mut s} Unit\n```\n\nfrom `App.Store` · **exposed**"
    );
    // a write leads to the declaration, like a read
    let written = STORE.find("c.count =").expect("the write") + 2;
    let definition = lsp.request(
        "textDocument/definition",
        &json!({ "textDocument": { "uri": uri(&store) }, "position": position(STORE, written) }),
    );
    let declared = STORE.find("count : Int").expect("the declaration");
    assert_eq!(
        definition["result"]["range"]["start"],
        position(STORE, declared),
        "{definition}"
    );
    let edited = STORE
        .replace("mut count", "atomic count")
        .replace("c.count = c.count + 1", "ignore c.id");
    change(&mut lsp, &store, 2, &edited);
    let field = hover_at(&mut lsp, &main, MAIN, "\", c.count");
    assert_eq!(
        field["contents"]["value"],
        "```flick\natomic count : Int\n```\n\nfield of `Counter` from `App.Store`"
    );
    lsp.close();
}

const REFUSED: &str = "module App.Main exposing (..)

import Fiber
import Ref

type alias Counter = { id : Int; mut count : Int }

type alias Shared = { atomic hits : Int }

rename : Counter ->{State} Unit
let rename c = c.id = 5

hit : String -> Shared ->{State} Unit
let hit name s = if name == \"Привет 🎉\" then () else s.hits = s.hits + 1

escape : Unit -> Unit -> Int
let escape () = mut {
  let a = Local.Array.make 1 0
  fun () -> Local.Array.length a
}

make_counter : Unit ->{Alloc} Owned Counter
let make_counter () = { id = 1; count = 0 }

twice : Unit ->{Alloc} (Owned Counter, Owned Counter)
let twice () =
  let c = make_counter ()
  let d = c
  (c, d)

fork : Unit ->{State, Async} Unit
let fork () = scope s {
  let cell = Ref.make 0
  let _ = Fiber.spawn s (fun _ -> ()) (task { Ref.set cell 1 })
  ()
}

next : { id : Int } -> { id : Int }
let next r = { ...r; id = r.id + 1 }
";

/// The code, the marked text, and the text and message of each related place.
type Refusal = (String, String, Vec<(String, String)>);

#[test]
fn storage_refusals_agree_with_the_command_line_and_lead_to_their_cause() {
    let dir = project(
        "lsp_storage_refusals",
        &[("flick.toml", LIB), ("src/App/Main.fl", REFUSED)],
    );
    let main = dir.join("src/App/Main.fl");
    let mut lsp = Lsp::start(&dir);
    open_source(&mut lsp, &uri(&main), REFUSED);
    let published = lsp.diagnostics(&uri(&main));
    let text = |range: &Value| {
        let (start, end) = (
            byte_offset(REFUSED, &range["start"]),
            byte_offset(REFUSED, &range["end"]),
        );
        REFUSED[start..end].to_owned()
    };
    let shown: Vec<Refusal> = published
        .iter()
        .map(|d| {
            let related = d["relatedInformation"].as_array().expect("related");
            (
                d["code"].as_str().expect("a code").to_owned(),
                text(&d["range"]),
                related
                    .iter()
                    .map(|r| {
                        (
                            text(&r["location"]["range"]),
                            r["message"].as_str().expect("a message").to_owned(),
                        )
                    })
                    .collect(),
            )
        })
        .collect();
    let pair = |a: &str, b: &str| (a.to_owned(), b.to_owned());
    let expected = [
        (
            "FLICK-T069",
            "id",
            vec![pair("id", "`Counter` declares `id` here")],
        ),
        (
            "FLICK-T069",
            "hits",
            vec![pair("hits", "`Shared` declares `hits` here")],
        ),
        (
            "FLICK-G002",
            "fun () -> Local.Array.length a",
            vec![pair("mut", "the fresh storage region starts here")],
        ),
        (
            "FLICK-T106",
            "c",
            vec![pair("c", "value moved here"), pair("c", "`c` bound here")],
        ),
        (
            "FLICK-T120",
            "Fiber.spawn",
            vec![pair("cell", "captures `cell` of type `Ref Int`")],
        ),
    ]
    .map(|(code, at, related)| (code.to_owned(), at.to_owned(), related));
    assert_eq!(shown, expected);
    let two_accesses = published[1]["message"].as_str().expect("a message");
    assert!(two_accesses.contains("are two accesses"), "{two_accesses}");

    let check = flick_in(&dir, &["check", "--diagnostics", "json"]);
    let reported: Vec<Value> = String::from_utf8_lossy(&check.stderr)
        .lines()
        .map(|l| serde_json::from_str(l).expect("NDJSON"))
        .filter(|e: &Value| e["type"] == "diagnostic")
        .collect();
    let place = |range: &Value| {
        let at = |end: &str| {
            let offset = range[end].as_u64().expect("an offset");
            position(REFUSED, usize::try_from(offset).expect("small"))
        };
        json!({ "start": at("start"), "end": at("end") })
    };
    assert_eq!(reported.len(), published.len());
    for (cli, editor) in reported.iter().zip(&published) {
        assert_eq!(cli["code"], editor["code"]);
        assert_eq!(place(&cli["range"]), editor["range"]);
        let related = |list: &Value, at: &dyn Fn(&Value) -> Value| -> Vec<(Value, Value)> {
            (list.as_array().expect("related").iter())
                .map(|r| (at(r), r["message"].clone()))
                .collect()
        };
        assert_eq!(
            related(&cli["related"], &|r| place(&r["range"])),
            related(&editor["relatedInformation"], &|r| r["location"]["range"]
                .clone()),
        );
        // merging a read and a write, or moving a value, changes the program
        let fixes = cli["fixes"].as_array().expect("fixes");
        assert!(fixes.iter().all(|f| f["edits"] == json!([])), "{fixes:?}");
    }
    lsp.close();
}
