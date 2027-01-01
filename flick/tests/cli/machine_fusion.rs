//! What is left of a known machine with its commands and view changed in the
//! JS of a release build, and what stays when the machine is not known.

use std::fs;

use super::spec_command::{LIB, PACKAGES};
use crate::common::{flick_in, project};

const DOOR: &str =
    "module Shop.Door exposing (Command(..), Event(..), Phase(..), Reason, State, model, step)

import Machine exposing (plugin machine)

machine Door {
  data { visits : Int }
  initial Closed { visits = 0 }
  state Closed | Open
  event Push | Knock
  command Ring Int

  on Closed + Push -> Open { visits = data.visits + 1 }
  on Closed + Knock when data.visits < 3 -> stay emit Ring data.visits
  on Open + Push -> Closed
  otherwise reject
}
";

const HOUSE: &str = "module Shop.House exposing (Task(..), hidden, knock, known, of, shown)

import Machine exposing (Decision, Model)
import Shop.Door as Door
import Shop.Hatch as Hatch

type Task = | Hear Door.Command | Look Hatch.Command

known : Door.State -> Door.Event -> Decision Door.State Task Door.Reason
let known state event = Machine.step (Machine.map_command Hear Door.model) state event

knock : Door.State -> Decision Door.State Task Door.Reason
let knock state = Machine.step (Machine.map_command Hear Door.model) state Door.Knock

hidden : Hatch.State -> Hatch.Event -> Decision Hatch.State Task Hatch.Reason
let hidden state event = Machine.step (Machine.map_command Look Hatch.model) state event

shown : Door.State -> Door.Phase
let shown state = Machine.observe (Machine.map_view .phase Door.model) state

of :
  Model state event Door.Command reason view -> state -> event -> Decision state Task reason
let of machine state event = Machine.step (Machine.map_command Hear machine) state event
";

/// The text of the function `name`, to the next export.
fn function<'a>(js: &'a str, name: &str) -> &'a str {
    let from = js
        .find(&format!("export const {name} = "))
        .expect("the function");
    let text = &js[from..];
    &text[..text[1..]
        .find("\nexport ")
        .map_or(text.len(), |end| end + 1)]
}

#[test]
fn a_known_machine_leaves_no_model_behind() {
    // one that keeps its `step` to itself
    let hatch = (DOOR.replace("Shop.Door", "Shop.Hatch"))
        .replace("machine Door", "machine Hatch")
        .replace("model, step)", "model)");
    let dir = project(
        "machine-fusion",
        &[
            ("flick.toml", &format!("{LIB}{PACKAGES}")),
            ("src/Shop/Door.fl", DOOR),
            ("src/Shop/Hatch.fl", &hatch),
            ("src/Shop/House.fl", HOUSE),
        ],
    );
    let build = || {
        let out = flick_in(&dir, &["build", "--target", "js", "--profile", "release"]);
        assert!(out.status.success(), "{out:?}");
        fs::read_to_string(dir.join("dist/Shop/House.js")).expect("the module")
    };
    let js = build();
    for name in ["known$2", "knock", "shown"] {
        let text = function(&js, name);
        assert!(!text.contains("$m_Machine.step"), "{text}");
        assert!(!text.contains("$m_Machine.map"), "{text}");
    }
    // one decision, and the commands of an accepted one changed in order
    let known = function(&js, "known$2");
    assert_eq!(
        known.matches("$m_Shop$Door.step$2(state, event)").count(),
        1,
        "{known}"
    );
    assert_eq!(known.matches("map_pure$2(Hear, ").count(), 1, "{known}");
    let accepted = known.find("\"Accepted").expect("a test of the decision");
    assert!(
        accepted < known.find("map_pure").expect("the change"),
        "{known}"
    );
    // a known event leaves the phase and the guard to be tested, and no list
    let knock = function(&js, "knock");
    assert!(!knock.contains("step$2("), "{knock}");
    assert!(!knock.contains("map_pure"), "{knock}");
    assert!(knock.contains(".visits < 3"), "{knock}");
    // a machine that comes from outside, or hides its step, is called as it is
    let of = function(&js, "of$3");
    assert!(of.contains("map_command$2(Hear, machine)"), "{of}");
    let hidden = function(&js, "hidden$2");
    assert!(hidden.contains("$m_Shop$Hatch.model"), "{hidden}");

    // the copy of the guard follows the machine it was taken from
    let wider = DOOR.replace("data.visits < 3", "data.visits < 5");
    fs::write(dir.join("src/Shop/Door.fl"), wider).expect("write");
    let js = build();
    let knock = function(&js, "knock");
    assert!(knock.contains(".visits < 5"), "{knock}");
}
