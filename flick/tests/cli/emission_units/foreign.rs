//! What a build knows of the host's code its modules bind: the file of a
//! binding belongs to the module that names it, and to no other unit.

use std::env::consts::EXE_SUFFIX;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use super::common::project;
use super::go::APP;
use super::{build_with, clean, differing, run};

const MAIN: &str = "module App.Main exposing (main)

import App.One
import App.Two
import Host
import Platform

main : Unit ->{IO, Host.Console; AppError} Unit
let main () = Platform.stdout_line (App.One.say () ++ App.Two.say ())
";

/// A module that binds a Go file of its own, and the file.
fn binding(module: &str, says: &str) -> (String, String) {
    let file = module.to_lowercase();
    (
        format!(
            "module App.{module} exposing (say)\n\nsay : Unit ->{{IO}} String\nforeign say from \"./{file}.mjs\" \"{file}Say\"\n"
        ),
        format!(
            "package main\n\nimport \"flick.app/flickrt\"\n\nfunc {file}Say(_ *flickrt.Fiber, _ flickrt.Value) flickrt.Value {{ return \"{says}\" }}\n"
        ),
    )
}

#[test]
#[ignore = "needs Go"]
fn an_edited_binding_file_emits_the_module_that_names_it() {
    let (one, one_go) = binding("One", "one ");
    let (two, two_go) = binding("Two", "two");
    let root = project(
        "emission-units-foreign",
        &[
            ("app/flick.toml", APP),
            ("app/src/App/Main.fl", MAIN),
            ("app/src/App/One.fl", &one),
            ("app/src/App/one.go", &one_go),
            ("app/src/App/Two.fl", &two),
            ("app/src/App/two.go", &two_go),
        ],
    );
    let file = root.join("app/src/App/one.go");
    let program = root.join(format!("app/dist/flick-main{EXE_SUFFIX}"));
    // what the program prints, and the modules summarized and units emitted
    let after = |says: &str| {
        fs::write(&file, binding("One", says).1).expect("write");
        let (files, counts) = build_with(&root, "cache", &[]);
        let ran = Command::new(&program).output().expect("it runs");
        assert_eq!(differing(&files, &clean(&root, &[])), Vec::<PathBuf>::new());
        let printed = String::from_utf8(ran.stdout).expect("text");
        (
            printed,
            counts.get("modules summarized").copied(),
            counts.get("units emitted").copied(),
        )
    };
    assert_eq!(after("one ").0, "one two\n");
    assert_eq!(after("1 "), ("1 two\n".into(), Some(1), Some(1)));
    // a generation of the whole program cannot tell what the file is for
    fs::write(&file, binding("One", "uno ").1).expect("write");
    let (_, counts) = build_with(&root, "cache", &["--emit-ir"]);
    let whole = (counts.get("units emitted"), counts["generations"]);
    assert_eq!(whole, (None, 1));

    // a file that goes is missed as a build that never saw it misses it
    fs::remove_file(&file).expect("remove");
    let said = |cache: &str| {
        let out = run(&root, cache, &[]);
        assert!(!out.status.success(), "{out:?}");
        let stderr = String::from_utf8(out.stderr).expect("text");
        let events = stderr
            .lines()
            .map(|line| serde_json::from_str::<serde_json::Value>(line).expect("an event"));
        let said: Vec<_> = events.filter(|e| e["type"] == "diagnostic").collect();
        assert!(!said.is_empty(), "{stderr}");
        said
    };
    let missed = said("cache");
    for name in [".flick", "dist"] {
        fs::remove_dir_all(root.join("app").join(name)).expect("the builds kept");
    }
    assert_eq!(missed, said("never"));
    assert_eq!(after("one ").0, "one two\n");
}
