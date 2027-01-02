//! `flick spec` on a machine among the parts it works with, the project of
//! `examples/verified-upload`.

use std::fs;
use std::path::Path;

use serde_json::Value;

use super::spec_policy;
use crate::common::{example, flick_in};

fn spec(dir: &Path, args: &[&str], code: i32) -> String {
    let [said, _] = spec_policy::spec(dir, args, code);
    said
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
    let same = spec(&dir, &replay, 1);
    let all = "7 the same, 0 not; 2 not enough to pass";
    assert!(same.contains(all), "{same}");
    // the machine is as it was, and the client is not
    change(&dir, "world.issued == 3", "world.issued >= 3");
    let other = spec(&dir, &replay, 1);
    let why = "the system is not the one that was checked";
    assert_eq!(other.matches(why).count(), 7, "{other}");
}

#[test]
fn a_system_that_cannot_be_checked_does_not_pass() {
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
    fs::write(dir.join("src/Shop/Rules.fl"), rules).expect("write");
    // a file could not hold this state
    let own = idle
        .replace("System Unit Action", "System (Int -> Int) Action")
        .replace("initial = ()", "initial = fun (x : Int) -> x");
    // a system that its module neither names nor imports is one too
    let made = idle
        .replace("Action(..), idle", "Action(..), made")
        .replace("idle : ", "made : Unit -> ")
        .replace("let idle =", "let made () =");
    let unnamed = "module Shop.Named exposing (idle)\n\nimport Shop.Idle as Idle\n\nlet idle = Idle.made ()\n";
    fs::write(
        dir.join("src/Shop/Named.fl"),
        "module Shop.Named exposing ()\n",
    )
    .expect("write");
    let why_not = |idle: &str, why: &str| {
        fs::write(dir.join("src/Shop/Idle.fl"), idle).expect("write");
        let said = spec(&dir, &["verify"], 1);
        assert!(said.contains(&format!("cannot check {why}")), "{said}");
        let [file, _] = spec_policy::spec(&dir, &["verify", "--json"], 1);
        spec_policy::described(&file);
        assert!(file.contains(why), "{file}");
    };
    let idles = "the machine of Shop.Upload in `idle`, which never calls it";
    why_not(idle, idles);
    // a list, also of one
    let shown = flick_in(&dir, &["inspect", "Shop.Rules", "--emit", "system"]);
    let shown: Vec<Value> = serde_json::from_slice(&shown.stdout).expect("a list");
    assert_eq!(shown.len(), 1);
    why_not(&own, "a function as a part of a value");
    fs::write(dir.join("src/Shop/Named.fl"), unnamed).expect("write");
    let rules = rules.replace("Shop.Idle as Idle", "Shop.Named as Idle");
    fs::write(dir.join("src/Shop/Rules.fl"), rules).expect("write");
    why_not(&made, idles);
}

/// A service that no model answers stops the claims about it, and the program
/// runs as before.
#[test]
fn a_model_still_to_write_stops_the_claims_and_not_the_program() {
    let dir = example("verified-upload", "examples/verified-upload-unmodelled");
    let sender = include_str!("../../../flick-core/tests/compiler/channels/Client.fl")
        .replace("module App.Client", "module Shop.Sender")
        .replace("App.Upload", "Shop.Upload");
    let rules = "module Shop.Rules exposing (Rules)

import Machine.Channel as Channel
import Machine.Spec exposing (plugin spec)
import Shop.Sender as Sender
import Shop.Upload as Upload

spec Rules for Upload {
  adapter Sender.volatile
  model Wire = todo
  invariant \"one outstanding commit\" on state = state.recipient.pending_count <= 1
}
";
    let program = "module Shop.Main exposing (main)

import Console
import Host

main : Unit ->{Host.Console} Unit
let main () = Console.log \"the shop is open\"
";
    let write = |name: &str, text: &str| {
        fs::write(dir.join(format!("src/Shop/{name}.fl")), text).expect("write");
    };
    write("Sender", &sender);
    write("Main", program);
    write(
        "Rules",
        &rules.replace("import Machine.Channel as Channel\n", ""),
    );
    let unknown = spec(&dir, &["verify"], 1);
    let why = "cannot check `Shop.Sender.system`";
    assert!(
        unknown.contains(why) && unknown.contains("a `todo`"),
        "{unknown}"
    );
    let ran = flick_in(&dir, &["run", "--target", "vm", "src/Shop/Main.fl"]);
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(said, "the shop is open\n", "{ran:?}");

    let bounded = "Channel.bounded { capacity = 2; attempts = 3; duplicates = true }";
    write("Rules", &rules.replace("todo", bounded));
    let found = spec(&dir, &["verify"], 0);
    assert!(
        found.contains("verified  one outstanding commit"),
        "{found}"
    );
}
