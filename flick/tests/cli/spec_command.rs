//! `flick spec` on a machine of a package: what it says, and its exit codes.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

use serde_json::{Value, json};

use crate::common::{flick_in, project};

const DOOR: &str = "module Shop.Door exposing (Event(..), Phase(..), State, model)

import Int
import Machine exposing (plugin machine)

machine Door {
  data { visits : Int }
  initial Closed { visits = 0 }
  state Closed | Open
  event Push | Knock

  on Closed + Push when data.visits < 1 -> Open { visits = data.visits + 1 }
  on Open + Push -> Closed
  on Open + Knock when Int.bit_and data.visits 1 == 1 -> stay
  otherwise reject
}
";

const RULES: &str = "module App.Rules exposing (..)

import Machine.Spec exposing (plugin spec)
import Shop.Door as Door

spec Once for Door {
  scenario \"opens once\" {
    start
    send Push
    expect phase Open
    send Push
    send Push expect rejected GuardFailed
  }
  invariant \"one visit\" on state = state.visits <= 1
}

spec Knocking for Door {
  scenario \"answers a knock\" {
    start
    send Push
    send Knock
  }
  invariant \"no visit\" on state = state.visits == 0
  explore bounded {
    max_depth 1
  }
}
";

pub const LIB: &str = "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n";
pub const PACKAGES: &str = concat!(
    crate::official_packages!(),
    "machine = \"",
    env!("CARGO_PKG_VERSION"),
    "\"\n"
);

fn said(out: &Output) -> String {
    let [out, err] = [&out.stdout, &out.stderr].map(|text| String::from_utf8_lossy(text));
    format!("{out}{err}")
}

/// A package with the machine and one with its rules, in directories of `name`.
fn shop_and_app(name: &str) -> [PathBuf; 2] {
    let shop = project(
        &format!("{name}/shop"),
        &[
            ("flick.toml", &format!("{LIB}{PACKAGES}")),
            ("src/Shop/Door.fl", DOOR),
        ],
    );
    let app = project(
        &format!("{name}/app"),
        &[
            (
                "flick.toml",
                &format!("{LIB}{PACKAGES}shop = {{ path = \"../shop\" }}\n"),
            ),
            ("src/App/Rules.fl", RULES),
        ],
    );
    [shop, app]
}

/// The package publishes the model of the machine, all of which can be checked.
fn publish(shop: &Path) -> PathBuf {
    let door = shop.join("src/Shop/Door.fl");
    let known = DOOR
        .replace("otherwise reject", "otherwise reject\n  publish model")
        .replace("Int.bit_and data.visits 1 == 1", "data.visits == 1");
    fs::write(&door, known).expect("write");
    door
}

fn run(dir: &Path, args: &[&str], code: i32, parts: &[&str]) {
    let out = flick_in(dir, args);
    let text = said(&out);
    assert_eq!(out.status.code(), Some(code), "{args:?}: {text}");
    for part in parts {
        assert!(text.contains(part), "{args:?}: no `{part}` in\n{text}");
    }
}

#[test]
fn spec_checks_a_machine_of_a_package() {
    let [shop, app] = shop_and_app("cli_spec");

    // the package keeps its rules
    run(
        &app,
        &["spec", "test"],
        1,
        &["`shop` keeps to itself", "publish model"],
    );
    let door = shop.join("src/Shop/Door.fl");
    let open = DOOR.replace("otherwise reject", "otherwise reject\n  publish model");
    fs::write(&door, &open).expect("write");
    run(
        &app,
        &["spec", "test", "Once"],
        0,
        &[
            "Once in App.Rules",
            "ok    opens once",
            "1 passed, 0 failed",
        ],
    );
    run(
        &app,
        &["spec", "test"],
        1,
        &[
            "FAIL  answers a knock",
            "1. Push: Closed { visits = 0 } -> Open { visits = 1 }",
            "1 passed, 1 failed",
        ],
    );
    run(
        &app,
        &["spec", "check", "Once"],
        1,
        &["Door.fl:", "cannot check `Int.", "in `Open + Knock`"],
    );
    run(
        &app,
        &["spec", "check", "Nope"],
        2,
        &["no spec is named `Nope`", "`Once`, `Knocking`"],
    );
    run(&shop, &["spec", "check"], 0, &["no specs"]);

    // a rule that cannot be checked keeps a search from an answer
    let verify = ["spec", "verify", "Once"];
    let unknown = ["unknown   one visit", "Door.fl:", "cannot check `Int."];
    run(&app, &verify, 1, &unknown);
}

#[test]
fn spec_verify_searches_the_machine_of_a_package() {
    let [shop, app] = shop_and_app("cli_spec_verify");
    publish(&shop);
    let verify = ["spec", "verify", "Once"];
    let states = "3 states, 3 steps, the furthest state 2 from the start";
    run(&app, &verify, 0, &["verified  one visit", states]);
    let broken = [
        "FAIL      no visit",
        "Rules.fl:",
        "does not hold in `Open { visits = 1 }`",
        "1. Push: Closed { visits = 0 } -> Open { visits = 1 }",
    ];
    run(&app, &["spec", "verify"], 1, &broken);
    // what a limit cuts off is not verified
    let rules = RULES.replace(
        "no visit\" on state = state.visits == 0",
        "few visits\" on state = state.visits < 9",
    );
    assert_ne!(rules, RULES);
    fs::write(app.join("src/App/Rules.fl"), rules).expect("write");
    let bounded = ["bounded   few visits", "2 passed, 0 failed"];
    run(&app, &["spec", "verify"], 0, &bounded);
    let finite = ["spec", "verify", "--require", "finite"];
    run(&app, &finite, 1, &["1 passed, 1 failed"]);
}

#[test]
fn spec_replay_repeats_what_was_found() {
    let [shop, app] = shop_and_app("cli_spec_replay");
    let door = publish(&shop);
    let file = app.join("found.json");
    let out = flick_in(&app, &["spec", "verify", "--json", "Once"]);
    assert_eq!(out.status.code(), Some(0), "{}", said(&out));
    fs::write(&file, &out.stdout).expect("write");
    let replay = ["spec", "replay", "found.json"];
    run(
        &app,
        &replay,
        0,
        &["same  Once: one visit", "1 the same, 0 not"],
    );
    let changed = fs::read_to_string(&door).expect("read");
    fs::write(&door, changed.replace("visits < 1", "visits <= 0")).expect("write");
    let stale = "the machine is not the one that was checked";
    run(
        &app,
        &replay,
        1,
        &["FAIL  Once: one visit", stale, "0 the same, 1 not"],
    );
    fs::write(&file, "{}").expect("write");
    run(
        &app,
        &replay,
        2,
        &["cannot replay `found.json`: no `flick-evidence` file"],
    );
}

/// Where a condition stands is shown and is no part of what was checked.
#[test]
fn a_spec_that_moved_is_the_same_claim_at_another_line() {
    let [shop, app] = shop_and_app("cli_spec_moved");
    publish(&shop);
    let found = || {
        let out = flick_in(&app, &["spec", "verify", "--json", "Once"]);
        assert_eq!(out.status.code(), Some(0), "{}", said(&out));
        serde_json::from_slice::<Value>(&out.stdout).expect("JSON")
    };
    let mut before = found();
    let file = app.join("src/App/Rules.fl");
    let moved = RULES.replacen("\nspec ", "\n// moved\n\nspec ", 1);
    assert_ne!(moved, RULES);
    fs::write(&file, moved).expect("write");
    let after = found();
    for record in before["records"].as_array_mut().expect("records") {
        let line = record["at"]["line"].as_u64().expect("a line");
        record["at"]["line"] = json!(line + 2);
    }
    assert_eq!(after, before);
}

const WORK: &str = "

import Machine exposing (plugin machine)

count : Int -> Int
let rec count n = if n >= 3 then 0 else count n

machine Job {
  data { tries : Int }
  initial Idle { tries = 0 }
  state Idle | Busy
  event Go
  command Work
  completion Work = Worked
  on Idle + Go -> Busy { tries = data.tries + 1 } emit Work
  on Busy + Worked -> Idle { tries = 0 }
  otherwise reject
}
";

const PART: &str = "module App.Part exposing (..)

import App.Job as Job
import Machine

let same = Job.model
let model = Machine.map_view (fun view -> { phase = view.phase; tries = view.tries * 9 }) Job.model
";

const OTHERS: &str = "module App.Rules exposing (..)

import App.Job as Job
import App.Other as Other
import App.Part as Part
import Machine.Spec exposing (plugin spec)

spec Own for Job {
  invariant \"one try\" on before, event, after = match event with
    | Machine.Spec.Completion Job.Worked -> after.tries == 0
    | _ -> after.tries <= 1
}

spec Wrapped for Part {
  invariant \"one try\" on state = state.tries <= 1
}

spec Mixed for Job {
  invariant \"never worked\" on before, event, after = match event with
    | Machine.Spec.Completion Other.Worked -> false
    | _ -> true
}
";

#[test]
fn spec_reads_the_rules_only_of_the_machine_it_names() {
    let job = |name: &str| format!("module App.{name} exposing (..){WORK}");
    let app = project(
        "cli_spec/names",
        &[
            ("flick.toml", &format!("{LIB}{PACKAGES}")),
            ("src/App/Job.fl", &job("Job")),
            ("src/App/Other.fl", &job("Other")),
            ("src/App/Part.fl", PART),
            ("src/App/Rules.fl", OTHERS),
        ],
    );
    run(&app, &["spec", "verify", "Own"], 0, &["verified  one try"]);
    let made = ["a machine made from the `machine` block of `App.Job`"];
    run(&app, &["spec", "verify", "Wrapped"], 1, &made);
    run(&app, &["spec", "check", "Wrapped"], 1, &made);
    let mixed = ["completions of the type `App.Other.Completion`"];
    run(&app, &["spec", "verify", "Mixed"], 1, &mixed);
    // a file tells of the specs that nothing was checked of
    let out = flick_in(&app, &["spec", "verify", "--json", "Own", "Mixed"]);
    assert_eq!(out.status.code(), Some(1), "{}", said(&out));
    fs::write(app.join("found.json"), &out.stdout).expect("write");
    let other = [
        "same  Own: one try",
        "FAIL  Mixed in App.Rules",
        "nothing was checked: cannot check completions",
        "1 the same, 1 not",
    ];
    run(&app, &["spec", "replay", "found.json"], 1, &other);

    // the value of the block under another name is the same machine
    let part = PART
        .replace("let model", "let shown")
        .replace("let same", "let model");
    fs::write(app.join("src/App/Part.fl"), part).expect("write");
    run(
        &app,
        &["spec", "verify", "Wrapped"],
        0,
        &["verified  one try"],
    );

    let slow = job("Job").replace(
        "Idle { tries = 0 }\n  state",
        "Idle { tries = count 0 }\n  state",
    );
    fs::write(app.join("src/App/Job.fl"), slow).expect("write");
    let first = ["Job.fl:", "a function that calls itself", "in `initial`"];
    run(&app, &["spec", "check", "Own"], 1, &first);
}
