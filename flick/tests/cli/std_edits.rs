//! An edit of the `std` a project is checked against: what is checked again
//! is what reads the changed names, in `std` and in the project alike.

use std::fs;
use std::path::Path;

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
