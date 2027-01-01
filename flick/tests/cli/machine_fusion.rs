//! What is left of a known machine with its commands and view changed in the
//! JS of a release build, and what stays when the machine is not known.

use std::fs;

use super::spec_command::{LIB, PACKAGES};
use crate::common::{flick_in, project};

const DOOR: &str =
    "module Shop.Door exposing (Command(..), Event(..), Phase(..), Reason, State, model)

import Machine exposing (plugin machine)

machine Door {
  data { visits : Int }
  initial Closed { visits = 0 }
  state Closed | Open
  event Push
  command Ring Int

  on Closed + Push when data.visits < 3 -> Open { visits = data.visits + 1 } emit Ring data.visits
  on Open + Push -> Closed
  otherwise reject
}
";

const HOUSE: &str = "module Shop.House exposing (Task(..), known, of, shown)

import Machine exposing (Decision, Model)
import Shop.Door as Door

type Task = | Hear Door.Command

known : Door.State -> Door.Event -> Decision Door.State Task Door.Reason
let known state event = Machine.step (Machine.map_command Hear Door.model) state event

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
    let dir = project(
        "machine-fusion",
        &[
            ("flick.toml", &format!("{LIB}{PACKAGES}")),
            ("src/Shop/Door.fl", DOOR),
            ("src/Shop/House.fl", HOUSE),
        ],
    );
    let out = flick_in(&dir, &["build", "--target", "js", "--profile", "release"]);
    assert!(out.status.success(), "{out:?}");
    let js = fs::read_to_string(dir.join("dist/Shop/House.js")).expect("the module");
    for name in ["known$2", "shown"] {
        let text = function(&js, name);
        assert!(!text.contains("$m_Machine"), "{text}");
    }
    // one decision, and the commands of an accepted one changed in order
    let known = function(&js, "known$2");
    assert_eq!(known.matches("decide$2(").count(), 1, "{known}");
    assert_eq!(known.matches("map_pure$2(Hear, ").count(), 1, "{known}");
    let accepted = known.find("\"Accepted").expect("a test of the decision");
    assert!(
        accepted < known.find("map_pure").expect("the change"),
        "{known}"
    );
    // a machine that comes from outside is called as it is
    let of = function(&js, "of$3");
    assert!(of.contains("map_command$2(Hear, machine)"), "{of}");
}
