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
