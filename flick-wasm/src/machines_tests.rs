use serde_json::{Value, from_str, json};

use crate::Session;
use crate::tests::populate_test_package;

const DOOR: &str = "module Main exposing (main)

import Host
import Machine exposing (plugin machine)
import Platform

machine Door {
  initial Open
  terminal Locked
  event Push | Lock

  state Open {
    initial Ajar
    state Ajar | Wide
    on Ajar + Push -> Wide
  }
  on Open + Lock -> Locked
  otherwise reject
}

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line \"дверь 🚪\"
";

fn session() -> Session {
    let mut session = Session::new();
    populate_test_package(
        &mut session.virtual_pkgs,
        "machine",
        flick_plugin_machine::MachinePlugin,
    );
    session.select_packages(vec!["machine".to_owned()]);
    session
}

fn machines(session: &mut Session, text: &str) -> Value {
    let found: Value = from_str(&session.update(text)).expect("diagnostics");
    let reply: Value = from_str(&session.machines()).expect("a reply");
    let errors = found.as_array().expect("a list").iter();
    let errors = errors.filter(|d| d["severity"] == "error").count();
    assert_eq!(reply["errors"], errors > 0, "{found}");
    assert_eq!(reply["elsewhere"], false, "{found}");
    reply["machines"].clone()
}

#[test]
fn the_machines_of_the_text_follow_its_edits() {
    let mut session = session();
    let shown = machines(&mut session, DOOR);
    let [door] = &shown.as_array().expect("machines")[..] else {
        panic!("one machine: {shown}");
    };
    assert_eq!(door["graph"]["name"], "Door");
    assert_eq!(door["unsupported"], Value::Null);
    let rules = door["source"]["rules"].as_object().expect("places");
    assert_eq!(rules.len(), 2, "{rules:?}");

    // a comment moves the places and leaves the machine what it was
    let moved = machines(
        &mut session,
        &DOOR.replace("machine Door", "// 🚪\nmachine Door"),
    );
    assert_eq!(moved[0]["digest"], door["digest"]);
    assert_eq!(moved[0]["graph"], door["graph"]);
    assert_ne!(moved[0]["source"], door["source"]);

    let renamed = machines(&mut session, &DOOR.replace("machine Door", "machine Gate"));
    assert_eq!(renamed[0]["graph"]["name"], "Gate");
    assert_eq!(renamed[0]["digest"], door["digest"]);

    let other = DOOR.replace("on Ajar + Push", "on Wide + Push");
    assert_ne!(machines(&mut session, &other)[0]["digest"], door["digest"]);

    let broken = DOOR.replace("-> Locked", "-> Nowhere");
    assert_eq!(machines(&mut session, &broken), Value::Array(Vec::new()));
    let none = "module Main exposing (x)\n\nx : Int\nlet x = 1\n";
    assert_eq!(machines(&mut session, none), Value::Array(Vec::new()));
}

fn run(session: &Session, choices: &Value) -> Value {
    let led = json!({ "module": "Main", "name": "State$machine", "choices": choices });
    from_str(&session.simulate(&led.to_string()).expect("a request")).expect("a reply")
}

#[test]
fn a_person_leads_the_machine_of_the_text() {
    let mut session = session();
    let door = machines(&mut session, DOOR);
    let push = json!({ "input": { "con": "Push" } });
    let choices = json!([push, push, { "input": { "con": "Lock" } }]);
    let ran = run(&session, &choices);
    assert_eq!(ran["digest"], door[0]["digest"]);
    let steps = ran["run"]["steps"].as_array().expect("steps").iter();
    let steps = steps.map(|step| json!([step["answer"], step["after"]["phase"]]));
    let expected = [
        json!([{ "is": "accepted" }, "Open.Wide"]),
        json!([{ "is": "rejected", "why": "Unhandled" }, "Open.Wide"]),
        json!([{ "is": "accepted" }, "Locked"]),
    ];
    assert_eq!(steps.collect::<Vec<_>>(), expected);

    // the same choices after an edit
    let other = DOOR.replace("on Open + Lock", "on Open + Push -> stay\n  on Open + Lock");
    machines(&mut session, &other);
    let again = run(&session, &choices);
    assert_ne!(again["digest"], ran["digest"]);
    assert_eq!(again["run"]["steps"][1]["answer"]["is"], "accepted");

    // a type that hides its constructors gets no form and no value
    let sealed = (DOOR.replace("Push | Lock", "Push | Lock (OrderedSet Int)"))
        .replace("Open + Lock ->", "Open + Lock _ ->")
        .replace(
            "import Platform",
            "import OrderedSet exposing (OrderedSet)\nimport Platform",
        );
    let sealed = machines(&mut session, &sealed);
    assert_eq!(sealed.as_array().map(Vec::len), Some(1));
    let lock = json!([{ "input": { "con": "Lock", "fields": [{ "con": "OrderedSet" }] } }]);
    let closed = &run(&session, &lock)["run"];
    assert_eq!(closed["forms"]["events"][1]["fields"][0]["kind"], "closed");
    assert_eq!(closed["stopped"]["why"], "closed");

    machines(&mut session, &DOOR.replace("-> Locked", "-> Nowhere"));
    assert_eq!(run(&session, &choices), json!({}));
}

const VAULT: &str = "module Vault exposing (Command(..), Event(..), Phase(..), Token, chart, initial, observe, step)

import Machine exposing (plugin machine)

type Token = Token Int

machine Vault {
  data { token : Token }
  initial Shut { token = Token 41 }
  state Shut
  terminal Open
  event Turn | Give Token
  command Note Token
  on Shut + Turn -> Open emit Note data.token
  on Shut + Give token -> stay { token }
  otherwise reject
  publish model
}
";

/// What a view of a module gets for the machine of another one.
fn from_elsewhere(vault: &str) -> Value {
    let mut session = session();
    let lib = json!({ "Vault.fl": vault }).to_string();
    assert!(session.register_package("project", &lib).is_ok());
    let main = "module Main exposing (start)\n\nimport Vault\n\nstart : Vault.State\nlet start = Vault.initial\n";
    let shown = machines(&mut session, main);
    assert_eq!(shown[0]["module"], "Vault", "{shown}");
    let led = json!({ "module": "Vault", "name": "State$machine", "choices": [{ "input": { "con": "Turn" } }] });
    from_str(&session.simulate(&led.to_string()).expect("a request")).expect("a reply")
}

#[test]
fn a_machine_of_another_module_tells_only_what_that_exposes() {
    let shown = VAULT.replace("Phase(..), Token,", "Phase(..), State, Token,");
    let ran = from_elsewhere(&shown);
    let run = &ran["run"];
    assert_eq!(run["steps"][0]["commands"], json!(["Note _"]), "{ran}");
    assert_eq!(
        run["start"]["fields"][0],
        json!({ "label": "token", "value": "_" })
    );
    assert_eq!(run["forms"]["events"][1]["fields"][0]["kind"], "closed");
    assert!(!ran.to_string().contains("41"), "{ran}");

    let why = |vault: &str| from_elsewhere(vault)["unsupported"]["what"].clone();
    let closed = shown.replace("Phase(..)", "Phase");
    assert_eq!(why(&closed), "names that their module does not expose");
    let kept = shown.replace("  publish model\n", "");
    assert_eq!(why(&kept), "rules that their module does not publish");
}
