use std::path::PathBuf;

use super::*;
use crate::common::example;
use crate::official_packages;
use crate::spec_policy::spec;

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

/// The project `App` with its lamp, and the package `Shop` that it uses.
fn app(name: &str) -> PathBuf {
    let packages = concat!(
        official_packages!(),
        "machine = \"",
        env!("CARGO_PKG_VERSION"),
        "\"\n"
    );
    let manifest = format!("schema-version = 1\n\n[project]\nkind = \"lib\"\n\n{packages}");
    project(
        &format!("{name}/shop"),
        &[("flick.toml", &manifest), ("src/Shop/Door.fl", DOOR)],
    );
    project(
        &format!("{name}/app"),
        &[
            (
                "flick.toml",
                &format!("{manifest}shop = {{ path = \"../shop\" }}\n"),
            ),
            ("src/App/Lamp.fl", LAMP),
        ],
    )
}

/// The server with this file open, and its document.
fn opened(app: &Path, file: &str) -> (Lsp, String) {
    let file = app.join(file);
    let text = fs::read_to_string(&file).expect("read");
    let document = uri(&file);
    let mut lsp = Lsp::start(app);
    lsp.notify("textDocument/didOpen", &json!({ "textDocument": { "uri": document, "languageId": "flick", "version": 1, "text": text } }));
    (lsp, document)
}

#[test]
fn the_machines_of_a_file_follow_its_edits() {
    let app = app("lsp_machines");
    let read = |dir: &Path, module: &str| -> Value {
        let out = flick_in(dir, &["inspect", module, "--emit", "machine"]);
        serde_json::from_slice(&out.stdout).unwrap_or_else(|_| panic!("{out:?}"))
    };
    let (mut lsp, document) = opened(&app, "src/App/Lamp.fl");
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
}

#[test]
fn a_person_leads_a_machine_of_the_file() {
    let (mut lsp, document) = opened(&app("lsp_machine_led"), "src/App/Lamp.fl");
    let mut led = |module: &str, choices: Value| {
        let run = json!({ "module": module, "name": "State$machine", "choices": choices });
        let params = json!({ "textDocument": { "uri": document }, "run": run });
        lsp.request("flick/simulate", &params)
    };
    let press = json!({ "input": { "con": "Press" } });
    let ran = led("App.Lamp", json!([press, press]))["result"].clone();
    assert_eq!(ran["version"], 1);
    assert!(ran["digest"].is_string(), "{ran}");
    let steps = &ran["run"]["steps"];
    assert_eq!(
        [&steps[0]["after"]["phase"], &steps[1]["after"]["phase"]],
        ["On", "Off"]
    );
    // a package keeps the rules of its own
    let door = led("Shop.Door", json!([]))["result"].clone();
    assert_eq!(door["run"], Value::Null);
    assert_eq!(
        door["unsupported"]["what"],
        "rules that their module does not publish"
    );
    let wrong = led("App.Lamp", json!([{ "event": "Press" }]));
    assert_eq!(wrong["error"]["code"], -32602, "{wrong}");
}

/// The client that takes any answer for one to its last attempt goes wrong at
/// the fifth action, and the one that is right does something else before.
#[test]
fn what_the_command_found_opens_in_the_editor() {
    let dir = example("verified-upload", "examples/verified-upload-editor");
    let [found, _] = spec(&dir, &["verify", "FaultyClient", "--json"], 1);
    let (mut lsp, document) = opened(&dir, "src/Shop/Upload.fl");
    let mut open = |system: Value| {
        let file = json!({ "text": found });
        let run =
            json!({ "module": "", "name": "", "choices": [], "system": system, "file": file });
        let params = json!({ "textDocument": { "uri": document }, "run": run });
        lsp.request("flick/simulate", &params)["result"].clone()
    };
    let faulty = open(Value::Null);
    assert_eq!(faulty["review"]["standing"]["is"], "again", "{faulty}");
    let evidence: Value = serde_json::from_str(&found).expect("JSON");
    let steps = evidence["records"][0]["evidence"]["steps"].as_array();
    let steps = steps.expect("the steps of a counterexample").len();
    let made = |answer: &Value| answer["run"]["steps"].as_array().map_or(0, Vec::len);
    assert_eq!((steps, made(&faulty)), (5, 5));

    let right = open(json!({ "module": "Shop.Client", "name": "volatile" }));
    let recorded = right["review"]["recorded"].as_array().expect("steps");
    let differs = recorded.iter().position(|one| one["differs"] == true);
    assert_eq!(differs, Some(4), "{right}");
    assert_eq!(right["run"]["steps"][3]["commands"], json!(["Stale 1"]));
    assert_eq!(right["run"]["steps"][4]["answer"]["is"], "rejected");
}
