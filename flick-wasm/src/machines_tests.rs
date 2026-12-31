use serde_json::{Value, from_str};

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
