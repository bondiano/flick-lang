//! `flick spec` on a machine among the parts it works with, the project of
//! `examples/verified-upload`.

use std::fs;
use std::path::Path;

use crate::common::{example, flick_in};

fn spec(dir: &Path, args: &[&str], code: i32) -> String {
    let out = flick_in(dir, &[&["spec"], args].concat());
    let [said, err] = [&out.stdout, &out.stderr].map(|text| String::from_utf8_lossy(text));
    assert_eq!(out.status.code(), Some(code), "{args:?}: {said}{err}");
    format!("{said}{err}")
}

fn change(dir: &Path, from: &str, to: &str) {
    let file = dir.join("src/Shop/Client.fl");
    let text = fs::read_to_string(&file).expect("read");
    assert!(text.contains(from), "{from}");
    fs::write(&file, text.replace(from, to)).expect("write");
}

#[test]
fn spec_verify_tries_every_order_of_the_actions_of_a_system() {
    let dir = example("verified-upload", "examples/verified-upload");
    let tested = spec(&dir, &["test"], 0);
    assert!(tested.contains("1 passed, 0 failed"), "{tested}");
    insta::assert_snapshot!(spec(&dir, &["verify"], 1));

    let found = spec(&dir, &["verify", "--json"], 1);
    fs::write(dir.join("found.json"), &found).expect("write");
    let replay = ["replay", "found.json"];
    let same = spec(&dir, &replay, 0);
    assert!(same.contains("7 the same, 0 not"), "{same}");
    // the machine is as it was, and the client is not
    change(&dir, "world.issued == 3", "world.issued >= 3");
    let other = spec(&dir, &replay, 1);
    let why = "the system is not the one that was checked";
    assert_eq!(other.matches(why).count(), 7, "{other}");
}

#[test]
fn a_system_without_the_machine_says_nothing_of_it() {
    let dir = example("verified-upload", "examples/verified-upload-idle");
    let idle = "module Shop.Idle exposing (Action(..), idle)

import Machine exposing (Decision(..))
import Machine.System as System exposing (System)
import Shop.Upload exposing (Phase(..))

type Action = Wait

idle : System Unit Action Unit Unit { phase : Phase }
let idle =
  System.make {
    initial = ()
    step = fun world Wait -> Accepted world []
    observe = fun _ -> { phase = Published }
    done = fun _ -> true
  }
";
    let rules = "module Shop.Rules exposing (Rules)

import Machine.Spec exposing (plugin spec)
import Shop.Idle as Idle
import Shop.Upload as Upload

spec Rules for Upload {
  adapter Idle.idle
}
";
    fs::write(dir.join("src/Shop/Idle.fl"), idle).expect("write");
    fs::write(dir.join("src/Shop/Rules.fl"), rules).expect("write");
    let said = spec(&dir, &["verify"], 1);
    let why = "cannot check the machine of Shop.Upload in `idle`, which never calls it";
    assert!(said.contains(why), "{said}");
}
