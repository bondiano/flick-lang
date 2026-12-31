use super::*;
use crate::official_packages;

const DOOR: &str = "module Shop.Door exposing (Event(..), Phase(..), State, initial, step)

import Machine exposing (plugin machine)

machine Door {
  initial Closed
  state Closed | Open
  event Push | Lock
  reason Worn

  on Closed + Push -> Open
  on Open + Push -> reject Worn
  otherwise reject
}
";

const LAMP: &str = "module App.Lamp exposing (..)

import Machine exposing (plugin machine)
import Shop.Door as Door

door : Door.State
let door = Door.initial

machine Lamp {
  initial Off
  state Off | On
  event Press
  on Off + Press -> On
  on On + Press -> Off
  otherwise reject
}
";

#[test]
fn the_machines_of_a_file_follow_its_edits() {
    let packages = concat!(
        official_packages!(),
        "machine = \"",
        env!("CARGO_PKG_VERSION"),
        "\"\n"
    );
    let manifest = format!("schema-version = 1\n\n[project]\nkind = \"lib\"\n\n{packages}");
    let shop = project(
        "lsp_machines/shop",
        &[("flick.toml", &manifest), ("src/Shop/Door.fl", DOOR)],
    );
    let app = project(
        "lsp_machines/app",
        &[
            (
                "flick.toml",
                &format!("{manifest}shop = {{ path = \"../shop\" }}\n"),
            ),
            ("src/App/Lamp.fl", LAMP),
        ],
    );
    let read = |dir: &Path, module: &str| -> Value {
        let out = flick_in(dir, &["inspect", module, "--emit", "machine"]);
        serde_json::from_slice(&out.stdout).unwrap_or_else(|_| panic!("{out:?}"))
    };
    let document = uri(&app.join("src/App/Lamp.fl"));
    let mut lsp = Lsp::start(&app);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": document, "languageId": "flick", "version": 1, "text": LAMP } }));
    let asked = json!({ "textDocument": { "uri": document } });
    let shown = lsp.request("flick/machines", &asked)["result"].clone();
    assert_eq!(
        [&shown["version"], &shown["errors"]],
        [&json!(1), &json!(false)]
    );
    let [lamp, door] = &shown["machines"].as_array().expect("machines")[..] else {
        panic!("two machines: {shown}");
    };
    // what the command line gives of the same files
    let own = read(&app, "App.Lamp");
    assert_eq!(
        [&lamp["name"], &lamp["digest"], &lamp["graph"]],
        [&own["name"], &own["digest"], &own["graph"]]
    );
    let closed = read(&app, "Shop.Door");
    assert_eq!(door["module"], "Shop.Door");
    assert_eq!(
        [&door["digest"], &door["graph"]],
        [&closed["digest"], &closed["graph"]]
    );
    assert_eq!(door["source"], Value::Null);
    assert!(!door.to_string().contains("Worn"), "{door}");

    // a machine that a person leads: a package keeps the rules of its own
    let mut led = |of: &Value, choices: Value| {
        let run = json!({ "module": of["module"], "name": of["name"], "choices": choices });
        let params = json!({ "textDocument": { "uri": document }, "run": run });
        lsp.request("flick/simulate", &params)
    };
    let press = json!({ "input": { "con": "Press" } });
    let ran = led(lamp, json!([press, press]))["result"].clone();
    assert_eq!(
        [&ran["version"], &ran["digest"]],
        [&json!(1), &lamp["digest"]]
    );
    let steps = &ran["run"]["steps"];
    assert_eq!(
        [&steps[0]["after"]["phase"], &steps[1]["after"]["phase"]],
        ["On", "Off"]
    );
    assert_eq!(led(door, json!([]))["result"], json!({ "version": 1 }));
    let wrong = led(lamp, json!([{ "event": "Press" }]));
    assert_eq!(wrong["error"]["code"], -32602, "{wrong}");

    // an edit that is not saved, with a wide character before the machine
    let mut change = |version: i32, text: &str| {
        lsp.notify("textDocument/didChange", &json!({ "textDocument": { "uri": document, "version": version }, "contentChanges": [{ "text": text }] }));
        lsp.request("flick/machines", &asked)["result"].clone()
    };
    let moved = change(
        2,
        &LAMP.replace("  on On + Press", "  // 🚪\n  on On + Press"),
    );
    assert_eq!(moved["machines"][0]["graph"], lamp["graph"]);
    let broken = change(3, &LAMP.replace("-> On", "-> Onn"));
    assert_eq!(
        broken,
        json!({ "version": 3, "errors": true, "elsewhere": false, "machines": [] })
    );
    let renamed = change(4, &LAMP.replace("Off", "Dark"));
    assert_eq!(renamed["machines"][0]["graph"]["start"], "Dark");
    let [before, _] = LAMP.split("machine Lamp").collect::<Vec<_>>()[..] else {
        panic!("one block");
    };
    let gone = change(5, before);
    assert_eq!(gone["errors"], false);
    assert_eq!(gone["machines"].as_array().map(Vec::len), Some(1), "{gone}");

    // a file that this one does not import has the only error
    fs::write(
        app.join("src/App/Other.fl"),
        "module App.Other exposing (x)\n\nx : Int\nlet x = \"no\"\n",
    )
    .expect("a file");
    let other = change(6, LAMP);
    assert_eq!(
        other,
        json!({ "version": 6, "errors": true, "elsewhere": true, "machines": [] })
    );
    let _ = shop;
}
