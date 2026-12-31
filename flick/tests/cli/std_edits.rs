//! An edit of the `std` a project is checked against: what is checked again
//! is what reads the changed names, in `std` and in the project alike.

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fs;
use std::path::Path;
use std::process::Command;

use crate::builtins_cache::copy_packages;
use crate::common::project;
use crate::module_store::{APP, reasons};

const MAIN: &str = "module App.Main exposing (main)

import App.Base exposing (x)
import Function
import Host
import Platform

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line (show (x, Function.spare))
";

/// The modules a check of `root/app` against the packages in `root` checked.
fn checked(root: &Path) -> Vec<String> {
    let mut all = reasons(root, Some(&root.join("std")));
    all.retain(|module| !module.ends_with(": taken from the store"));
    all
}

#[test]
fn an_edit_of_std_reaches_the_modules_that_name_what_it_changed() {
    let root = project(
        "std-edits",
        &[
            ("app/flick.toml", APP),
            (
                "app/src/App/Base.fl",
                "module App.Base exposing (x)\n\nx : Int\nlet x = 1\n",
            ),
            ("app/src/App/Main.fl", MAIN),
        ],
    );
    let function = copy_packages(&root).join("src/Function.fl");
    let text = fs::read_to_string(&function).expect("a module of std");
    let with = |rest: &str| fs::write(&function, format!("{text}\n{rest}")).expect("write");
    let none: [&str; 0] = [];

    with("spare : Int\nlet spare = 1\n");
    assert_eq!(checked(&root).len(), 2, "the first check");
    with("spare : Int\nlet spare = 2\n");
    assert_eq!(checked(&root), none, "a body");
    with("spare : Int\nlet spare = 2\n\nunnamed : Int\nlet unnamed = 3\n");
    assert_eq!(checked(&root), none, "a value that no module names");
    with("spare : Float\nlet spare = 2.0\n");
    let changed = ["App.Main: implicit packages"];
    assert_eq!(checked(&root), changed, "a value of another type");
    with("spare : Int\nlet spare = 1\n");
    assert_eq!(checked(&root), none, "as it was at first");
    with("spare : Int\nlet spare = 1\n\ntype Spare = Spare\n");
    assert_eq!(checked(&root).len(), 2, "a type, which every module knows");
}

/// Builds `root/app` with the cache directory `cache`: how many built-in
/// modules the run checked, and the files it keeps of them.
fn built(root: &Path, cache: &str) -> (u64, BTreeMap<OsString, Vec<u8>>) {
    let app = root.join("app");
    let _ = fs::remove_dir_all(app.join(".flick"));
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["build", "--timings", "--diagnostics", "json"])
        .current_dir(app)
        .env("FLICK_STD_PATH", root.join("std"))
        .env("XDG_CACHE_HOME", root.join(cache))
        .output()
        .expect("flick runs");
    assert!(out.status.success(), "{out:?}");
    let said = String::from_utf8([out.stdout, out.stderr].concat()).expect("UTF-8");
    let timings = (said.lines())
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .find(|event| event["type"] == "timings")
        .expect("a timings event");
    let checked = (timings["counters"].as_array().expect("counters"))
        .iter()
        .find(|counter| counter["label"] == "built-in modules checked")
        .and_then(|counter| counter["count"].as_u64());
    let files = (fs::read_dir(root.join(cache).join("flick")).expect("a cache"))
        .map(|entry| entry.expect("an entry"))
        .filter(|entry| entry.file_name().to_string_lossy().starts_with("builtins-"))
        .map(|entry| (entry.file_name(), fs::read(entry.path()).expect("a file")))
        .collect();
    (checked.unwrap_or(0), files)
}

/// What a run keeps of the built-in modules after an edit, for which it took
/// most of them from the run before, is what a run without that one keeps.
#[test]
fn a_run_after_an_edit_of_std_keeps_what_a_clean_one_does() {
    let main = "module App.Main exposing (main)\n\nimport Host\nimport Platform\n\nmain : Unit ->{Host.Console; AppError} Unit\nlet main () = Platform.stdout_line \"\"\n";
    let root = project(
        "std-edits-files",
        &[("app/flick.toml", APP), ("app/src/App/Main.fl", main)],
    );
    let std = copy_packages(&root);
    let text = |module: &str| {
        let path = std.join(format!("src/{module}.fl"));
        fs::read_to_string(&path)
            .map(|text| (path, text))
            .expect("a module of std")
    };
    let (function, latch) = (text("Function"), text("Latch"));
    let function =
        |rest: &str| fs::write(&function.0, format!("{}\n{rest}", function.1)).expect("write");
    let header = "module Latch exposing (..)\n";
    let imports = latch
        .1
        .replace(header, &format!("{header}\nimport Function\n"));
    let latch = |rest: &str| fs::write(&latch.0, format!("{imports}\n{rest}")).expect("write");
    function("spare : Int\nlet spare = 1\n");
    latch("spare_too : Int\nlet spare_too = Function.spare\n");
    assert!(
        built(&root, "cache").0 > 100,
        "the first run checks them all"
    );
    function("spare : Int\nlet spare = 2\n\nunnamed : Int\nlet unnamed = 3\n");
    assert_eq!(built(&root, "cache").0, 1, "a body and an unnamed value");
    function("spare : Float\nlet spare = 2.0\n");
    latch("spare_too : Float\nlet spare_too = Function.spare\n");
    let (checked, kept) = built(&root, "cache");
    assert_eq!(checked, 2, "a value and the module that names it");
    let (_, clean) = built(&root, "clean");
    assert!(clean.len() >= 2, "{:?}", clean.keys());
    for (name, bytes) in &clean {
        assert!(kept.get(name) == Some(bytes), "{} differs", name.display());
    }
}
