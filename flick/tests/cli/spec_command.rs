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
}

spec Knocking for Door {
  scenario \"answers a knock\" {
    start
    send Push
    send Knock
  }
}
";

fn said(out: &Output) -> String {
    let [out, err] = [&out.stdout, &out.stderr].map(|text| String::from_utf8_lossy(text));
    format!("{out}{err}")
}

#[test]
fn spec_checks_a_machine_of_a_package() {
    let lib = "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n";
    let packages = concat!(
        crate::official_packages!(),
        "machine = \"",
        env!("CARGO_PKG_VERSION"),
        "\"\n"
    );
    let shop = project(
        "cli_spec/shop",
        &[
            ("flick.toml", &format!("{lib}{packages}")),
            ("src/Shop/Door.fl", DOOR),
        ],
    );
    let app = project(
        "cli_spec/app",
        &[
            (
                "flick.toml",
                &format!("{lib}{packages}shop = {{ path = \"../shop\" }}\n"),
            ),
            ("src/App/Rules.fl", RULES),
        ],
    );
    let run = |dir: &Path, args: &[&str], code: i32, parts: &[&str]| {
        let out = flick_in(dir, args);
        let text = said(&out);
        assert_eq!(out.status.code(), Some(code), "{args:?}: {text}");
        for part in parts {
            assert!(text.contains(part), "{args:?}: no `{part}` in\n{text}");
        }
    };

    // the package keeps its rules
    run(
        &app,
        &["spec", "test"],
        1,
        &["`shop` keeps to itself", "publish model"],
    );
    let open = DOOR.replace("otherwise reject", "otherwise reject\n  publish model");
    fs::write(shop.join("src/Shop/Door.fl"), open).expect("write");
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
}
