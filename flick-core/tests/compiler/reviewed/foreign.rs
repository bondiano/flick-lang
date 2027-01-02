//! A file about a machine of another module than the viewed one: which of them
//! may be opened there, and what of the values it tells.

use std::fmt::Write as _;

use serde_json::{Value, json};

use super::{asked, marked, of_module, opened_in, told, verified};
use crate::traces::attempts::whole;
use crate::traces::{event, run, shown, text, turn};

const VAULT: &str = "module App.Vault exposing (..)

import Machine exposing (plugin machine)

opaque type Token = Token Int

next : Token -> Token
let next token =
  let (Token number) = token
  Token (number + 41)

machine Vault {
  data { token : Token }
  initial Shut { token = Token 1 }
  state Shut | Open
  event Turn | Try Token | Leave
  command Log Token
  reason Held Token
  on Shut + Turn -> Open { token = next data.token } emit Log data.token
  on Shut + Try _ -> stay
  on Open + Leave -> Shut
  on Open + Turn -> reject Held data.token
  otherwise reject
  publish model
}
";

const DOOR: &str = "module App.Door exposing (..)

import App.Vault as Vault

closed : Vault.Phase
let closed = Vault.Shut
";

/// It has no import of the machine.
const YARD: &str = "module App.Yard exposing (..)

type Yard = Yard
";

const MODULES: [(&str, &str); 3] = [("Vault", VAULT), ("Door", DOOR), ("Yard", YARD)];

fn took(phase: &str, token: i32, commands: &[&str]) -> Value {
    let commands: Vec<_> = commands.iter().copied().map(shown).collect();
    let view = shown(&format!("{{ phase = {phase}, token = Token {token} }}"));
    json!({ "_tag": "Took", "_0": { "view": view, "commands": commands } })
}

fn held(token: i32) -> Value {
    json!({ "_tag": "Refused", "_0": shown(&format!("Denied (Held (Token {token}))")) })
}

fn file(lines: &[Value]) -> String {
    text(&of_module("App.Vault", &MODULES, whole(lines)))
}

#[test]
fn values_of_a_hidden_type_are_compared_and_never_told() {
    let again = event("Turn");
    let opens = |token| turn(1, &event("Turn"), &took("Open", token, &["Log (Token 1)"]));
    let mut out = String::new();
    for (name, lines) in [
        ("as it was", vec![opens(42), turn(2, &again, &held(42))]),
        ("another value", vec![opens(43), turn(2, &again, &held(43))]),
        ("a command of another", {
            let took = took("Open", 42, &["Log (Token 2)"]);
            vec![turn(1, &event("Turn"), &took), turn(2, &again, &held(42))]
        }),
        (
            "a reason of another",
            vec![opens(42), turn(2, &again, &held(43))],
        ),
        (
            "no refusal",
            vec![opens(42), turn(2, &again, &took("Open", 42, &[]))],
        ),
        (
            "a wrong input",
            vec![turn(1, &event("Try (Token 7)"), &took("Open", 1, &[]))],
        ),
    ] {
        let found = opened_in("App.Door", &MODULES, asked(&file(&lines), 0, None));
        writeln!(out, "== {name}\n{}", told(&found)).expect("text");
        let run = serde_json::to_string(&found.run).expect("JSON");
        assert!(!run.contains("42") && !run.contains("Token 7"), "{run}");
        let review = found.review.expect("a review");
        let expected = review.facts.difference.map(|it| it.expected);
        assert!(expected.is_none_or(|text| !text.contains("42")), "{out}");
    }
    insta::assert_snapshot!(out);
}

#[test]
fn a_file_opens_only_beside_a_module_that_knows_its_machine() {
    let opens = turn(1, &event("Turn"), &took("Open", 9, &[]));
    let file = file(&[opens]);
    let refused = |viewed: &str, modules: &[(&str, &str)]| {
        let found = opened_in(viewed, modules, asked(&file, 0, None));
        assert!(found.run.is_none() && found.review.is_none());
        assert!(found.unsupported.is_none());
        found.refused.expect("a reason")
    };
    let yard = refused("App.Yard", &MODULES);
    assert!(yard.contains("App.Vault"), "{yard}");
    let kept = VAULT.replace("  publish model\n", "");
    let door = refused("App.Door", &[("Vault", &kept), ("Door", DOOR)]);
    assert!(door.contains("publish") && !door.contains("42"), "{door}");
    // an imported one is opened, and its own module sees all
    for viewed in ["App.Door", "App.Vault"] {
        let found = opened_in(viewed, &MODULES, asked(&file, 0, None));
        assert_eq!(marked(&found), [1], "{viewed}");
    }
}

/// The steps are of the machine in the claim, and the spec is of another one.
#[test]
fn evidence_about_a_machine_that_its_spec_is_not_of_is_not_led_through_that_spec() {
    let lamp = "module App.Upload exposing (..)

import Machine exposing (plugin machine)

machine Lamp {
  data { left : Int }
  initial On { left = 1 }
  state On | Off
  event Press
  on On + Press -> Off
  otherwise reject
}
";
    let copy = lamp
        .replace("module App.Upload", "module App.Copy")
        .replace("machine Lamp", "machine Copy");
    let rules = super::rules(
        "spec Rules for Upload {\n  invariant \"never off\" on state = state.phase == Upload.On\n}\n",
    );
    let modules = [("Upload", lamp), ("Copy", &*copy), ("Rules", &*rules)];
    let mut file: Value = serde_json::from_str(&verified(&modules)).expect("JSON");
    let machine = &mut file["records"][0]["claim"]["machine"];
    machine["module"] = json!("App.Copy");
    machine["name"] = json!("State");
    let found = opened_in("App.Copy", &modules, asked(&file.to_string(), 0, None));
    let review = found.review.expect("a review");
    assert_eq!(format!("{:?}", review.standing), "Changed(\"the machine\")");
    let _ = run;
}
