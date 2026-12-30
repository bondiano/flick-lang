//! `flick spec` on a machine of a package: what it says, and its exit codes.

use std::fs;
use std::path::Path;
use std::process::Output;

use crate::common::{flick_in, project};

const DOOR: &str = "module Shop.Door exposing (Event(..), Phase(..), State, model)

import List
import Machine exposing (plugin machine)

machine Door {
  data { visits : Int }
  initial Closed { visits = 0 }
  state Closed | Open
  event Push | Knock

  on Closed + Push when data.visits < 1 -> Open { visits = data.visits + 1 }
  on Open + Push -> Closed
  on Open + Knock when List.any (== data.visits) [1] -> stay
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

const LIB: &str = "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n";
const PACKAGES: &str = concat!(
    crate::official_packages!(),
    "machine = \"",
    env!("CARGO_PKG_VERSION"),
    "\"\n"
);

fn said(out: &Output) -> String {
    let [out, err] = [&out.stdout, &out.stderr].map(|text| String::from_utf8_lossy(text));
    format!("{out}{err}")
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
    let shop = project(
        "cli_spec/shop",
        &[
            ("flick.toml", &format!("{LIB}{PACKAGES}")),
            ("src/Shop/Door.fl", DOOR),
        ],
    );
    let app = project(
        "cli_spec/app",
        &[
            (
                "flick.toml",
                &format!("{LIB}{PACKAGES}shop = {{ path = \"../shop\" }}\n"),
            ),
            ("src/App/Rules.fl", RULES),
        ],
    );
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
        &["Door.fl:", "cannot check `List.", "in `Open + Knock`"],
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
    let unknown = ["unknown   one visit", "Door.fl:", "cannot check `List."];
    run(&app, &verify, 1, &unknown);
    let known = open.replace("List.any (== data.visits) [1]", "data.visits == 1");
    fs::write(&door, known).expect("write");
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

const WORK: &str = "

import Machine exposing (plugin machine)

count : Int -> Int
let rec count n = if n <= 0 then 0 else count (n - 1)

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
        "Idle { tries = count 3 }\n  state",
    );
    fs::write(app.join("src/App/Job.fl"), slow).expect("write");
    let first = ["Job.fl:", "a function that calls itself", "in `initial`"];
    run(&app, &["spec", "check", "Own"], 1, &first);
}
