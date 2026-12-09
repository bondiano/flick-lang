//! A forwarding `fun` and the form `flick check --fix` writes for it
//! (FLICK-T097) run the same code at the same time: an application hole
//! runs its arguments at each call, a partial application of values and a
//! reference run nothing when made, and a composition with a section is
//! the section of both.

use std::fs;

use crate::common::{flick_in, project};

const MANIFEST: &str = concat!(
    "\
schema-version = 1

[project]
kind = \"app\"
entry = \"App.Main\"

[build]
target = \"vm\"
environment = \"vm/native\"

[lint]
short-functions = \"warn\"
",
    crate::official_packages!()
);

const MAIN: &str = "\
module App.Main exposing (main)

import Host
import Platform

type alias Item = { price : Float }

traced : String -> Int ->{Host.Console} Int
let traced label n =
  Platform.stdout_line label
  n

add : Int -> Int -> Int
let add a b = a + b

main : Unit ->{Host.Console} Unit
let main () =
  let hole = fun x -> add (traced \"argument\" 1) x
  Platform.stdout_line \"hole made\"
  Platform.stdout_line (show (hole 10))
  Platform.stdout_line (show (hole 20))
  let partial = fun x -> add 1 x
  Platform.stdout_line (show (List.map partial [1, 2]))
  let reference = fun x -> traced \"called\" x
  Platform.stdout_line \"partial made\"
  Platform.stdout_line (show (reference 3))
  let scaled = .price >> (* 0.5)
  Platform.stdout_line (show (scaled { price = 3.0 }))
";

/// What the program prints, worked out from the rules above, not from a run.
const EXPECTED: &str = "\
hole made
argument
11
argument
21
[2, 3]
partial made
called
3
1.5
";

#[test]
fn a_forwarding_function_runs_as_its_shorter_form_does() {
    let dir = project(
        "forwarding_timing",
        &[("flick.toml", MANIFEST), ("src/App/Main.fl", MAIN)],
    );
    let run = |when: &str| {
        let out = flick_in(&dir, &["run"]);
        assert!(out.status.success(), "{when}: {out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), EXPECTED, "{when}");
    };
    run("as written");

    let fixed = flick_in(&dir, &["check", "--fix", "--only", "FLICK-T097"]);
    assert!(fixed.status.success(), "{fixed:?}");
    let source = fs::read_to_string(dir.join("src/App/Main.fl")).expect("source");
    for form in [
        "let hole = add (traced \"argument\" 1) _",
        "let partial = add 1",
        "let reference = traced \"called\"",
        "let scaled = (_.price * 0.5)",
    ] {
        assert!(source.contains(form), "{form} in:\n{source}");
    }
    run("in the shorter forms");

    let again = flick_in(&dir, &["check"]);
    let reports = String::from_utf8_lossy(&again.stderr);
    assert!(!reports.contains("FLICK-T097"), "{reports}");
}
