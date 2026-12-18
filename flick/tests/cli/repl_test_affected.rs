//! `:test --affected` through controlled edits: the suites the change of the
//! last accepted revision reaches run, each with its reason, with the
//! outcomes of an independent `flick test` run; the other suites start no
//! test; the first revision runs them all; a run keeps its revision.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use serde_json::Value;

use crate::common::{APP, project};
use crate::repl_test_command::{Repl, cli, text};

const MAIN: &str = "module App.Main exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n";

fn calc(triple: &str) -> String {
    format!(
        "module App.Calc exposing (double, triple)\n\ndouble : Int -> Int\nlet double n = n * 2\n\ntriple : Int -> Int\nlet triple n = {triple}\n"
    )
}

/// A suite checking `function`, whose `marks` test writes `marker`: a run
/// of the suite leaves it behind.
fn suite(name: &str, function: &str, expected: u32, marker: &Path) -> String {
    let marker = marker.to_string_lossy().replace('\\', "\\\\");
    format!(
        r#"module App.{name} exposing (tests)

import App.Calc
import File
import Test

tests : List Test.Test
let tests = [
  Test.test "{function}" (fun () -> Test.equal {expected} (App.Calc.{function} 2)),
  Test.effect_test "marks" (task {{
    provide File.node {{
      File.write_text "{marker}" "ran"
    }}
  }}),
]
"#
    )
}

/// Each test of a JSON report by its full name, with its outcome.
fn outcomes(report: &str) -> BTreeMap<String, String> {
    let report: Value = serde_json::from_str(report).unwrap_or_else(|e| panic!("{e}: {report}"));
    let tests = report["tests"].as_array().expect("tests");
    let outcome = |test: &Value| {
        let name = test["name"].as_str().expect("name").to_owned();
        (name, test["status"].as_str().expect("status").to_owned())
    };
    tests.iter().map(outcome).collect()
}

/// What `:test --affected` printed before its report, and the report's outcomes.
fn affected_run(repl: &mut Repl, shown: &str) -> (String, BTreeMap<String, String>) {
    let printed = repl.run(":test --affected --reporter json --seed 3", "it", shown);
    let start = printed.find('{').unwrap_or(printed.len());
    let (header, report) = printed.split_at(start);
    let report = if report.is_empty() {
        BTreeMap::new()
    } else {
        outcomes(report)
    };
    (header.to_owned(), report)
}

/// The outcomes of a `flick test` run of every suite.
fn full_run(dir: &Path) -> BTreeMap<String, String> {
    outcomes(&text(
        &cli(dir, &["--reporter", "json", "--seed", "3"]).stdout,
    ))
}

/// Whether a run of each suite left its marker, which is then removed.
fn ran(markers: &[&PathBuf]) -> Vec<bool> {
    let ran = markers.iter().map(|m| m.exists()).collect();
    for marker in markers {
        let _ = fs::remove_file(marker);
    }
    ran
}

#[test]
fn affected_runs_the_suites_an_edit_reaches() {
    let dir = project(
        "repl_test_affected",
        &[
            ("flick.toml", APP),
            ("src/App/Main.fl", MAIN),
            ("src/App/Calc.fl", &calc("n * 3")),
        ],
    );
    let doubles = dir.join("double.marker");
    let triples = dir.join("triple.marker");
    fs::create_dir_all(dir.join("test/App")).expect("test dir");
    let double_suite = suite("DoubleTest", "double", 4, &doubles);
    fs::write(dir.join("test/App/DoubleTest.fl"), double_suite).expect("write suite");
    let triple_suite = suite("TripleTest", "triple", 6, &triples);
    fs::write(dir.join("test/App/TripleTest.fl"), triple_suite).expect("write suite");
    let markers = [&doubles, &triples];
    let calc_path = dir.join("src/App/Calc.fl");

    let mut repl = Repl::start(&dir);
    repl.run("let kept = 41", "kept + 1", "42 : Int");

    // the first revision has no change to follow: every suite runs
    let (header, first) = affected_run(&mut repl, "42 : Int");
    assert_eq!(
        header,
        "tests of rev 1\nevery suite: rev 1 is the first accepted revision\n"
    );
    assert_eq!(ran(&markers), [true, true]);
    let before = full_run(&dir);
    assert_eq!(ran(&markers), [true, true]);
    assert_eq!(first, before);
    assert!(first.values().all(|status| status == "passed"), "{first:?}");

    // a broken `triple` runs its suite alone, which fails as in a full run
    fs::write(&calc_path, calc("n * 3 + 1")).expect("break triple");
    repl.run(":reload", "kept", "41 : Int");
    let (header, broken) = affected_run(&mut repl, "41 : Int");
    assert_eq!(
        header,
        "tests of rev 2\naffected by the change from rev 1:\n  App.TripleTest: App.Calc.triple changed (App.TripleTest.tests ← App.Calc.triple)\nnot affected: App.DoubleTest\n"
    );
    assert_eq!(ran(&markers), [false, true]);
    let full = full_run(&dir);
    ran(&markers);
    let skipped = |(name, _): &(&String, &String)| name.starts_with("App.DoubleTest");
    let mut expected: BTreeMap<_, _> = before.iter().filter(skipped).collect();
    expected.extend(broken.iter());
    assert_eq!(full.iter().collect::<BTreeMap<_, _>>(), expected);
    assert_eq!(broken["App.TripleTest > triple"], "failed", "{broken:?}");

    // the repair runs the failing suite again, which passes
    fs::write(&calc_path, calc("n * 3")).expect("repair triple");
    repl.run(":reload", "kept", "41 : Int");
    let (header, repaired) = affected_run(&mut repl, "41 : Int");
    assert!(
        header
            .starts_with("tests of rev 3\naffected by the change from rev 2:\n  App.TripleTest: "),
        "{header}"
    );
    assert_eq!(ran(&markers), [false, true]);
    assert_eq!(
        repaired,
        before
            .into_iter()
            .filter(|(name, _)| name.starts_with("App.TripleTest"))
            .collect()
    );

    // a later edit leaves the run with the revision it started from
    fs::write(&calc_path, calc("n * 3").replace("n * 2", "n + n")).expect("edit double");
    let (header, _) = affected_run(&mut repl, "41 : Int");
    assert!(
        header.starts_with("tests of rev 3 (the files changed since; `:reload` to test them)\naffected by the change from rev 2:\n  App.TripleTest: "),
        "{header}"
    );
    assert_eq!(ran(&markers), [false, true]);

    let (status, stderr) = repl.quit();
    assert!(
        !status.success(),
        "the failed run is an error of the session"
    );
    assert!(stderr.contains("tests of rev 2 failed"), "{stderr}");
}

/// A project whose `App.Calc` is in the library `calc` it depends on by
/// path, with `main` as `App.Main`, the suites of the first test, and the
/// markers they leave.
fn with_library(name: &str, main: &str) -> (PathBuf, [PathBuf; 2]) {
    let app = APP.replacen(
        "\n[project]",
        "calc = { path = \"../lib\" }\n\n[project]",
        1,
    );
    let lib = "schema-version = 1\n\n[package]\nname = \"calc\"\nversion = \"0.1.0\"\n\n[project]\nkind = \"lib\"\n";
    let dir = project(name, &[]);
    let markers = [dir.join("double.marker"), dir.join("triple.marker")];
    let files = [
        ("app/flick.toml", app),
        ("app/src/App/Main.fl", main.to_owned()),
        (
            "app/test/App/DoubleTest.fl",
            suite("DoubleTest", "double", 4, &markers[0]),
        ),
        (
            "app/test/App/TripleTest.fl",
            suite("TripleTest", "triple", 6, &markers[1]),
        ),
        ("lib/flick.toml", lib.to_owned()),
        ("lib/src/App/Calc.fl", calc("n * 3")),
    ];
    for (path, content) in files {
        fs::create_dir_all(dir.join(path).parent().expect("parent")).expect("dir");
        fs::write(dir.join(path), content).expect("write");
    }
    (dir, markers)
}

/// A revision takes in the edits of a library with the project modules
/// importing it, and the suites reaching what changed run.
#[test]
fn a_path_dependency_edit_runs_the_suites_that_use_it() {
    let main = |extra: &str| {
        format!(
            "module App.Main exposing (main, six)\n\nimport App.Calc\n\nsix : Int\nlet six = App.Calc.triple 2\n\nmain : Unit -> Unit\nlet main () = (){extra}\n"
        )
    };
    let (dir, markers) = with_library("repl_test_affected_dependency", &main(""));
    let markers = [&markers[0], &markers[1]];
    let mut repl = Repl::start(&dir.join("app"));
    repl.run("let kept = 41", "kept + 1", "42 : Int");
    affected_run(&mut repl, "42 : Int");
    assert_eq!(ran(&markers), [true, true]);

    // a project edit makes the next revision, which recompiles the library
    fs::write(dir.join("lib/src/App/Calc.fl"), calc("n * 3 + 1")).expect("break triple");
    let main_path = dir.join("app/src/App/Main.fl");
    fs::write(&main_path, main("\n\nlet unused = 1")).expect("edit main");
    repl.run(":reload", "kept", "41 : Int");
    let (header, broken) = affected_run(&mut repl, "41 : Int");
    assert_eq!(
        header,
        "tests of rev 2\naffected by the change from rev 1:\n  App.TripleTest: App.Calc.triple changed (App.TripleTest.tests ← App.Calc.triple)\nnot affected: App.DoubleTest\n"
    );
    assert_eq!(ran(&markers), [false, true]);
    assert_eq!(broken["App.TripleTest > triple"], "failed", "{broken:?}");
    repl.quit();
}

/// A library module only the tests import is read from disk, which no
/// revision pins: a suite reaching it runs every suite.
#[test]
fn a_library_module_only_the_tests_import_runs_every_suite() {
    let (dir, markers) = with_library("repl_test_affected_unpinned", MAIN);
    let markers = [&markers[0], &markers[1]];
    let mut repl = Repl::start(&dir.join("app"));
    repl.run("let kept = 41", "kept + 1", "42 : Int");
    affected_run(&mut repl, "42 : Int");
    assert_eq!(ran(&markers), [true, true]);

    fs::write(dir.join("lib/src/App/Calc.fl"), calc("n * 3 + 1")).expect("break triple");
    let main = format!("{MAIN}\nlet unused = 1\n");
    fs::write(dir.join("app/src/App/Main.fl"), main).expect("edit main");
    repl.run(":reload", "kept", "41 : Int");
    let (header, outcomes) = affected_run(&mut repl, "41 : Int");
    assert_eq!(
        header,
        "tests of rev 2\nevery suite: App.DoubleTest reaches App.Calc.double of the library calc, which only the tests load: no revision pins it\n"
    );
    assert_eq!(ran(&markers), [true, true]);
    assert_eq!(
        outcomes["App.TripleTest > triple"], "failed",
        "{outcomes:?}"
    );
    repl.quit();
}
