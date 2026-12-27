//! `std` through the ordinary package resolver: a project that declares it,
//! by path or by the release shorthand that `FLICK_STD_PATH` stands for here,
//! imports `Monoids` like any module of a package, and the diagnostics name
//! the import or the dependency it lacks.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use flick_core::build::go::executable;
use flick_core::project::config::official_source;

use crate::common::{flick_in, project};

const MAIN: &str = "module App.Main exposing (main)

import Monoids exposing (Sum(..), Product(..), First(..), Last(..), Min(..), Max(..))
import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  let xs = [3, 1, 4, 1, 5]
  Platform.stdout_line (show (fold_map Sum xs))
  Platform.stdout_line (show (fold_map Product xs))
  Platform.stdout_line (show (fold_map (fun x -> First (Some x)) xs))
  Platform.stdout_line (show (fold_map (fun x -> Last (Some x)) xs))
  Platform.stdout_line (show (combine (Min 3) (Min 1)) ++ \" \" ++ show (combine (Max 3) (Max 1)))
  Platform.stdout_line (show (fold_map Sum (Some 7)))
";

const PRINTED: &str = "Sum 14\nProduct 60\nFirst (Some 3)\nLast (Some 5)\nMin 1 Max 3\nSum 7\n";

/// `Monoids.Sum` named without the import of its module.
const UNIMPORTED: &str = "module App.Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (Monoids.Sum 2.0))
";

fn std_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std")
}

/// An app whose `[dependencies]` holds `dependencies`, with `main` as its
/// entry module.
fn app(name: &str, dependencies: &str, main: &str) -> PathBuf {
    let manifest = format!(
        "schema-version = 1\n\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n\n[dependencies]\n{dependencies}"
    );
    project(
        name,
        &[("flick.toml", &manifest), ("src/App/Main.fl", main)],
    )
}

fn by_path() -> String {
    format!("std = {{ path = \"{}\" }}\n", std_dir().display())
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// The JSON diagnostics of `flick check` in `dir`.
fn diagnostics(dir: &Path) -> Vec<serde_json::Value> {
    let out = flick_in(dir, &["check", "--offline", "--diagnostics", "json"]);
    (text(&out.stderr).lines())
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .filter(|v| v["type"] == "diagnostic")
        .collect()
}

fn with_code<'a>(found: &'a [serde_json::Value], code: &str) -> &'a serde_json::Value {
    let hit = found.iter().find(|d| d["code"] == code);
    hit.unwrap_or_else(|| panic!("no {code} in {found:#?}"))
}

#[test]
fn a_project_that_declares_std_imports_monoids_and_runs_its_instances() {
    let dir = app("std-monoids-path", &by_path(), MAIN);
    let checked = flick_in(&dir, &["check", "--offline"]);
    assert_eq!(checked.status.code(), Some(0), "{}", text(&checked.stderr));
    let ran = flick_in(&dir, &["run", "--offline", "--target", "vm"]);
    assert_eq!(ran.status.code(), Some(0), "{}", text(&ran.stderr));
    assert_eq!(text(&ran.stdout), PRINTED);
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn monoids_of_std_run_on_js() {
    let dir = app("std-monoids-js", &by_path(), MAIN);
    let ran = flick_in(&dir, &["run", "--offline", "--target", "js"]);
    assert_eq!(ran.status.code(), Some(0), "{}", text(&ran.stderr));
    assert_eq!(text(&ran.stdout), PRINTED);
}

#[test]
#[ignore = "needs Go"]
fn monoids_of_std_run_on_go() {
    let dir = app("std-monoids-go", &by_path(), MAIN);
    let manifest = fs::read_to_string(dir.join("flick.toml")).expect("the manifest");
    let granted = manifest.replacen(
        "schema-version = 1\n",
        "schema-version = 1\n\n[tools]\n\"flick/go\" = [\"go\"]\n",
        1,
    );
    fs::write(dir.join("flick.toml"), granted).expect("the manifest");
    let built = flick_in(&dir, &["build", "--offline", "--target", "go"]);
    assert!(built.status.success(), "{}", text(&built.stderr));
    let ran = Command::new(dir.join("dist").join(executable("main")))
        .output()
        .expect("the program runs");
    assert!(ran.status.success(), "{}", text(&ran.stderr));
    assert_eq!(text(&ran.stdout), PRINTED);
}

#[test]
fn the_release_shorthand_is_the_checkout_std_under_flick_std_path() {
    // cargo sets `FLICK_STD_PATH`, which stands for a declared `std`
    let dir = app("std-monoids-shorthand", "std = \"0.5.0\"\n", MAIN);
    let checked = flick_in(&dir, &["check", "--offline"]);
    assert_eq!(checked.status.code(), Some(0), "{}", text(&checked.stderr));
}

#[test]
fn a_module_of_std_without_its_import_gets_the_import_fix() {
    let dir = app("std-monoids-unimported", &by_path(), UNIMPORTED);
    let found = diagnostics(&dir);
    let missing = with_code(&found, "FLICK-R022");
    assert_eq!(
        missing["message"],
        "module `Monoids` of the package `std` is not imported"
    );
    let fix = &missing["fixes"][0];
    assert_eq!(fix["safe"], true, "{fix}");
    assert_eq!(fix["edits"][0]["replacement"], "\nimport Monoids");
    assert!(
        found.iter().all(|d| d["code"] != "FLICK-T001"),
        "R022 stands for T001: {found:#?}"
    );
    let fixed = flick_in(&dir, &["check", "--offline", "--fix"]);
    let source = fs::read_to_string(dir.join("src/App/Main.fl")).expect("the module");
    assert!(
        source.contains("\nimport Platform\nimport Monoids\n"),
        "{source}"
    );
    assert!(
        !text(&fixed.stderr).contains("FLICK-R022"),
        "{}",
        text(&fixed.stderr)
    );
}

#[test]
fn monoids_without_std_declared_gets_the_dependency_fix() {
    let dir = app("std-monoids-undeclared", "", MAIN);
    let found = diagnostics(&dir);
    let undeclared = with_code(&found, "FLICK-R021");
    assert_eq!(
        undeclared["message"],
        "module `Monoids` belongs to the package `std`, which is not declared"
    );
    let entry = format!("std = \"{}\"", flick_core::DEFAULT_STD_VERSION);
    let fix = &undeclared["fixes"][0];
    assert_eq!(fix["safe"], true, "{fix}");
    assert_eq!(fix["edits"][0]["path"], "flick.toml");
    assert_eq!(fix["edits"][0]["replacement"], format!("\n{entry}"));
    flick_in(&dir, &["check", "--offline", "--fix"]);
    let manifest = fs::read_to_string(dir.join("flick.toml")).expect("the manifest");
    assert!(
        manifest.ends_with(&format!("[dependencies]\n{entry}\n")),
        "{manifest}"
    );
    let checked = flick_in(&dir, &["check", "--offline"]);
    assert_eq!(checked.status.code(), Some(0), "{}", text(&checked.stderr));

    // the qualifier alone, without an import, is the same missing package
    let dir = app("std-monoids-undeclared-qualifier", "", UNIMPORTED);
    let found = diagnostics(&dir);
    with_code(&found, "FLICK-R021");
}

#[test]
fn std_prelude_is_imported_unless_the_dependency_turns_it_off() {
    let probe = "module App.Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show Std.Prelude.nothing_here)
";
    // with the prelude, the qualifier names the module, which lacks the name
    let dir = app("std-prelude-on", &by_path(), probe);
    let found = diagnostics(&dir);
    let missing = with_code(&found, "FLICK-T001");
    assert_eq!(
        missing["message"],
        "`Std.Prelude` does not export `nothing_here`"
    );
    // without it, the module of the declared package needs its import
    let off = format!(
        "std = {{ path = \"{}\", prelude = false }}\n",
        std_dir().display()
    );
    let dir = app("std-prelude-off", &off, probe);
    let found = diagnostics(&dir);
    let unimported = with_code(&found, "FLICK-R022");
    assert_eq!(
        unimported["message"],
        "module `Std.Prelude` of the package `std` is not imported"
    );
}

#[test]
fn a_project_module_named_like_a_module_of_std_is_a_duplicate() {
    let dir = app("std-duplicate-module", &by_path(), MAIN);
    fs::write(
        dir.join("src/Monoids.fl"),
        "module Monoids exposing (x)\n\nx : Int\nlet x = 1\n",
    )
    .expect("a module of the project");
    let found = diagnostics(&dir);
    let duplicate = with_code(&found, "FLICK-R002");
    assert_eq!(
        duplicate["message"],
        "module `Monoids` is also a module of the package `std`"
    );
    let related = &duplicate["related"][0];
    assert_eq!(related["path"], "flick.toml", "{duplicate}");
    assert_eq!(
        related["message"],
        "`std` is declared here and provides `Monoids`"
    );
}

#[test]
fn a_project_module_named_like_a_built_in_module_is_a_duplicate() {
    // the project's `Duration` once stood for std's own, and their types mixed
    for (module, owner) in [
        ("Duration", "the package `std`"),
        ("Int", "the package `std`"),
        ("Fiber", "the language"),
    ] {
        let dir = app(&format!("std-duplicate-{module}"), &by_path(), MAIN);
        fs::write(
            dir.join(format!("src/{module}.fl")),
            format!("module {module} exposing (T(..))\n\ntype T = Mine String\n"),
        )
        .expect("a module of the project");
        let found = diagnostics(&dir);
        assert_eq!(
            with_code(&found, "FLICK-R002")["message"],
            format!("module `{module}` is also a module of {owner}")
        );
    }
}

const HASH: &str = "5e0a7c3d9b2f41e8a6c0d4b7f1e3a5c9d2b8f0e6a4c1d7b3e9f5a0c2d8b6e4f1";

/// `flick <args>` in `dir` with the package store `store`.
fn in_store(dir: &Path, store: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .env("FLICK_STORE", store)
        .output()
        .expect("flick runs")
}

#[test]
fn a_locked_offline_install_keeps_the_shorthand_pinned() {
    // the official release `std = "0.5.0"` names, as a fetch left it
    let manifest = fs::read_to_string(std_dir().join("flick.toml")).expect("std's manifest");
    let store = project(
        "std-shorthand-store",
        &[
            (&format!("{HASH}/packages/std/flick.toml"), &manifest),
            (
                &format!("{HASH}/packages/std/src/Monoids.fl"),
                "module Monoids\n",
            ),
        ],
    );
    let key = official_source("std", "0.5.0").key();
    let lock = format!(
        "version = 1\n\n[[package]]\nname = \"std\"\nversion = \"0.5.0\"\nsource = \"{key}#0123abcd\"\nchecksum = \"sha256:{HASH}\"\n"
    );
    let dir = app("std-shorthand-locked", "std = \"0.5.0\"\n", MAIN);
    fs::write(dir.join("flick.lock"), &lock).expect("the lock");
    let installed = in_store(&dir, &store, &["install", "--locked", "--offline"]);
    assert!(installed.status.success(), "{}", text(&installed.stderr));
    assert_eq!(
        fs::read_to_string(dir.join("flick.lock")).expect("the lock"),
        lock
    );
    // the checkout's `std` stands for the locked one here
    let checked = in_store(&dir, &store, &["check", "--offline"]);
    assert_eq!(checked.status.code(), Some(0), "{}", text(&checked.stderr));
}

/// An official package is a project of its own too: its modules that the
/// run builds in are checked in, not loaded again as the project's.
#[test]
fn an_official_package_checks_as_its_own_root() {
    let process = std_dir().with_file_name("process");
    let checked = flick_in(&process, &["check", "--offline"]);
    assert_eq!(checked.status.code(), Some(0), "{}", text(&checked.stderr));
}

#[test]
fn pack_of_std_checks_the_modules_it_does_not_build_in() {
    let package = "schema-version = 1\n\n[package]\nname = \"std\"\nversion = \"0.5.0\"\n\n[project]\nkind = \"lib\"\n";
    let good = "module Extra exposing (twice)\n\ntwice : Int -> Int\nlet twice n = n * 2\n";
    let dir = project(
        "std-pack-ordinary",
        &[
            ("flick.toml", package),
            ("src/Extra.fl", good),
            (
                "src/Broken.fl",
                "module Broken exposing (x)\n\nx : Int\nlet x = \"not a number\"\n",
            ),
        ],
    );
    let out = dir.join("out");
    let out_dir = out.to_string_lossy();
    let broken = flick_in(&dir, &["pack", "--out-dir", &out_dir]);
    assert!(!broken.status.success(), "{}", text(&broken.stdout));
    assert!(
        text(&broken.stderr).contains("FLICK-T003"),
        "{}",
        text(&broken.stderr)
    );
    assert!(!out.exists(), "no tarball of a package that does not check");

    fs::remove_file(dir.join("src/Broken.fl")).expect("the broken module");
    // the ordinary pack of a library: a `todo` left in it is refused
    let unfinished =
        "module Later exposing (later)\n\nlater : Int -> Int\nlet later n = todo \"later\"\n";
    fs::write(dir.join("src/Later.fl"), unfinished).expect("an unfinished module");
    let refused = flick_in(&dir, &["pack", "--out-dir", &out_dir]);
    assert!(!refused.status.success(), "{}", text(&refused.stdout));
    assert!(
        text(&refused.stderr).contains("FLICK-P024"),
        "{}",
        text(&refused.stderr)
    );
    assert!(!out.exists(), "no tarball of a package with a `todo`");

    fs::remove_file(dir.join("src/Later.fl")).expect("the unfinished module");
    let packed = flick_in(&dir, &["pack", "--out-dir", &out_dir]);
    assert!(packed.status.success(), "{}", text(&packed.stderr));
    assert!(
        text(&packed.stdout).contains("std-0.5.0"),
        "{}",
        text(&packed.stdout)
    );
}
