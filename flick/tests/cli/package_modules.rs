//! A module is its package's: a project, or a library it uses, may have one
//! with the path of an official module, and each keeps its own types.

use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use flick_core::build::go::executable;

use crate::common::{flick_in, project};

/// The project's own `Duration`, `Int`, `Scope`, `Schema` and `Monoids`
/// beside the official ones, by an import, by the package's name, through
/// derived code and as arguments of a parameterized module; and a library
/// with a `Trie` of its own.
const MAIN: &str = "module App.Main exposing (main)

import Host
import Platform
import Schedule
import Duration exposing (Duration(..))
import std.Duration as Time
import Schema
import Scope
import Monoids
import std.Monoids as Std
import App.Both
import Box
import my-box.Trie as Pins

type alias User = { name : String; age : Int }
  deriving Schema

name : Duration -> String
let name d = match d with
  | Mine text -> text

main : Unit ->{Host.Console} Unit
let main () =
  let _ = Schedule.spaced Time.zero
  let _ = Schedule.spaced Box.wait
  Platform.stdout_line (name (Mine \"mine\"))
  Platform.stdout_line (Schema.name ++ \", \" ++ Scope.name ++ \", \" ++ Monoids.name)
  Platform.stdout_line (show (combine (Std.Sum 1) (Std.Sum 2)))
  Platform.stdout_line (App.Both.Own.twice 5 ++ \"; \" ++ App.Both.Official.twice 5)
  Platform.stdout_line (Box.text (Box.Box (Pins.Pins 4)))
";

const PRINTED: &str =
    "mine\nown Schema, own Scope, own Monoids\nSum 3\nown int, own int; 5, 5\n4 pins\n";

fn files(target: &str) -> Vec<(String, String)> {
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std");
    let std = format!("std = {{ path = \"{}\" }}\n", std.display());
    let mut files = vec![
        (
            "app/flick.toml",
            format!(
                "schema-version = 1\n\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n\n[build]\ntarget = \"{target}\"\n\n[tools]\n\"flick/go\" = [\"go\"]\n\n[dependencies]\n{std}my-box = {{ path = \"../my-box\" }}\n"
            ),
        ),
        ("app/src/App/Main.fl", MAIN.to_owned()),
        (
            "app/src/Duration.fl",
            "module Duration exposing (Duration(..))\n\ntype Duration = Mine String\n".to_owned(),
        ),
        (
            "app/src/Int.fl",
            "module Int exposing (to_string)\n\nto_string : Int -> String\nlet to_string _ = \"own int\"\n".to_owned(),
        ),
        (
            "app/src/App/Sig.fl",
            "module App.Sig exposing (Shown, Twice)\n\ntype module Shown =\n  to_string : Int -> String\n\ntype module Twice =\n  twice : Int -> String\n".to_owned(),
        ),
        (
            "app/src/App/Twice.fl",
            "module App.Twice(M : App.Sig.Shown) : App.Sig.Twice exposing (twice)\n\ntwice : Int -> String\nlet twice n = M.to_string n ++ \", \" ++ M.to_string n\n".to_owned(),
        ),
        (
            "app/src/App/Both.fl",
            "module App.Both exposing (Own, Official)\n\nimport Int\nimport std.Int as Std\nimport App.Twice\n\nmodule Own = App.Twice(Int)\n\nmodule Official = App.Twice(Std)\n".to_owned(),
        ),
        (
            "my-box/flick.toml",
            format!(
                "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n[package]\nname = \"my-box\"\nversion = \"0.1.0\"\n\n[dependencies]\n{std}"
            ),
        ),
        (
            "my-box/src/Trie.fl",
            "module Trie exposing (Trie(..), text)\n\ntype Trie = Pins Int\n\ntext : Trie -> String\nlet text m = match m with\n  | Pins n -> \"\\{n} pins\"\n".to_owned(),
        ),
        (
            "my-box/src/Box.fl",
            "module Box exposing (Box(..), text, wait)\n\nimport Trie exposing (Trie)\nimport std.Duration as Time\nimport std.Trie as Std\n\ntype Box = Box Trie\n\ntext : Box -> String\nlet text b = match b with\n  | Box m -> Trie.text m\n\nsize : Std.Trie Int -> Int\nlet size = Std.size\n\nwait : Time.Duration\nlet wait = Time.zero\n".to_owned(),
        ),
    ];
    let named = ["Schema", "Scope", "Monoids"].map(|module| {
        (
            format!("app/src/{module}.fl"),
            format!(
                "module {module} exposing (name)\n\nname : String\nlet name = \"own {module}\"\n"
            ),
        )
    });
    let files = files.drain(..).map(|(path, text)| (path.to_owned(), text));
    files.chain(named).collect()
}

/// The app of [`files`] in a fresh directory `name`, for `target`.
fn app(name: &str, target: &str) -> PathBuf {
    let files = files(target);
    let files: Vec<_> = files
        .iter()
        .map(|(p, t)| (p.as_str(), t.as_str()))
        .collect();
    project(name, &files).join("app")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

fn runs_on(target: &str) {
    let dir = app(&format!("package-modules-{target}"), target);
    // the second run takes the library from the cache of the first
    for _ in 0..2 {
        let ran = flick_in(&dir, &["run", "--offline", "--target", target]);
        assert_eq!(ran.status.code(), Some(0), "{}", text(&ran.stderr));
        assert_eq!(text(&ran.stdout), PRINTED);
    }
}

#[test]
fn modules_of_one_path_run_beside_each_other() {
    runs_on("vm");
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn modules_of_one_path_run_on_js() {
    runs_on("js");
}

#[test]
#[ignore = "needs Go"]
fn modules_of_one_path_run_on_go() {
    let dir = app("package-modules-go", "go");
    let built = flick_in(&dir, &["build", "--offline"]);
    assert!(built.status.success(), "{}", text(&built.stderr));
    let ran = Command::new(dir.join("dist").join(executable("main")))
        .output()
        .expect("the program runs");
    assert_eq!(text(&ran.stdout), PRINTED);
}

#[test]
fn types_of_one_path_do_not_mix() {
    let dir = app("package-modules-mixed", "js");
    let main = MAIN.replace(
        "Schedule.spaced Time.zero",
        "Schedule.spaced (Mine \"text\")",
    );
    fs::write(dir.join("src/App/Main.fl"), main).expect("the entry");
    let out = flick_in(&dir, &["check", "--offline"]);
    let shown = text(&out.stderr);
    let expected = "expected `std.Duration.Duration`, found `Duration.Duration`";
    assert!(shown.contains(expected), "{shown}");
    assert!(!shown.contains("__"), "an id in {shown}");
}

#[test]
fn a_package_before_the_path_must_have_the_module() {
    let dir = app("package-modules-unknown", "js");
    let main = MAIN.replace("import std.Duration as", "import my-box.Mpa as");
    fs::write(dir.join("src/App/Main.fl"), main).expect("the entry");
    let shown = text(&flick_in(&dir, &["check", "--offline"]).stderr);
    assert!(shown.contains("unknown module `my-box.Mpa`"), "{shown}");
}

/// The files a build writes for JavaScript keep the paths sources write.
#[test]
fn javascript_files_have_the_path_of_the_module() {
    let dir = app("package-modules-files", "js");
    let built = flick_in(&dir, &["build", "--offline"]);
    assert!(built.status.success(), "{}", text(&built.stderr));
    for file in ["Duration.js", "Int.js", "_flick/Duration.js"] {
        assert!(dir.join("dist").join(file).is_file(), "no {file}");
    }
}

/// The TypeScript form of the project's type is not one of the official type
/// of the same path.
#[test]
fn a_projection_keeps_the_forms_of_modules_of_one_path_apart() {
    let dir = app("package-modules-forms", "js");
    let own =
        "module Duration exposing (Duration(..))\n\n@ts \"Mine\"\ntype Duration = Mine String\n";
    fs::write(dir.join("src/Duration.fl"), own).expect("the project's module");
    let waits = "module App.Waits exposing (wait, mine)\n\nimport Duration\nimport std.Duration as Time\n\nwait : Unit -> Time.Duration\nlet wait () = Time.zero\n\nmine : Unit -> Duration.Duration\nlet mine () = Duration.Mine \"a\"\n";
    fs::write(dir.join("src/App/Waits.fl"), waits).expect("the module");
    let inspected = flick_in(&dir, &["inspect", "App.Waits", "--emit", "mapping"]);
    let shown = text(&inspected.stdout);
    let exported = |name: &str| {
        (shown
            .split("\\n")
            .find(|line| line.contains(&format!("const {name}:"))))
        .unwrap_or_else(|| panic!("no {name} in {shown}{}", text(&inspected.stderr)))
    };
    assert!(exported("mine").ends_with("=> Mine;"), "{shown}");
    assert!(exported("wait").ends_with(".Duration;"), "{shown}");
}

/// The REPL and `inspect` take and show the paths sources write.
#[test]
fn the_repl_and_inspect_name_modules_by_path() {
    let dir = app("package-modules-repl", "js");
    let inspected = flick_in(&dir, &["inspect", "Duration", "--emit", "iface"]);
    let shown = text(&inspected.stdout);
    assert!(shown.contains("Mine"), "{shown}{}", text(&inspected.stderr));

    let mut repl = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--color", "never"])
        .current_dir(&dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("the REPL starts");
    let lines = "import std.Duration as Time\n:browse Duration\nDuration.Mine \"a\"\nTime.to_millis Time.zero\n:browse Time\nMonoids.name\nimport std.Duration\nDuration.to_millis Duration.infinity\nimport my-box.Trie as Pins\nPins.text (Pins.Pins 7)\n";
    let mut input = repl.stdin.take().expect("its input");
    input.write_all(lines.as_bytes()).expect("the phrases");
    drop(input);
    let out = repl.wait_with_output().expect("the REPL ends");
    let shown = text(&out.stdout) + &text(&out.stderr);
    for part in [
        "module Duration\n",
        "Mine : String -> Duration",
        "Some 0",
        "to_millis :",
        "own Monoids",
        "None : Option Float",
        "7 pins",
    ] {
        assert!(shown.contains(part), "no {part:?} in {shown}");
    }
    assert!(!shown.contains("__"), "an id in {shown}");
}
