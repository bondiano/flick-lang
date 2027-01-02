//! What a build knows of the host's code its modules bind: a file of the
//! host belongs to the module that binds it, and to no other unit.

use std::fs;
use std::path::PathBuf;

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

/// A module that binds a file of the host beside it.
fn module(name: &str) -> String {
    let file = name.to_lowercase();
    format!(
        "module App.{name} exposing (say)\n\nsay : Unit ->{{IO}} String\nforeign say from \"./{file}.mjs\" \"{file}Say\"\n"
    )
}

/// The file `file` of `target`, whose function says `says`.
fn host(target: &str, file: &str, says: &str) -> String {
    match target {
        "go" => format!(
            "package main\n\nimport \"flick.app/flickrt\"\n\nfunc {file}Say(_ *flickrt.Fiber, _ flickrt.Value) flickrt.Value {{ return \"{says}\" }}\n"
        ),
        _ => format!("export const {file}Say = () => \"{says}\"\n"),
    }
}

/// Edits a file that a module binds: `read` tells how many modules the
/// emission reads it for.
fn edited(target: &str, extension: &str, read: u64) {
    let path = |file: &str| format!("app/src/App/{file}.{extension}");
    let root = project(
        &format!("emission-units-foreign-{target}"),
        &[
            ("app/flick.toml", APP),
            ("app/src/App/Main.fl", MAIN),
            ("app/src/App/One.fl", &module("One")),
            (&path("one"), &host(target, "one", "first")),
            ("app/src/App/Two.fl", &module("Two")),
            (&path("two"), &host(target, "two", "two")),
        ],
    );
    let file = root.join(path("one"));
    let args = ["--target", target];
    // the modules summarized and the units emitted after the edit
    let after = |says: &str| {
        fs::write(&file, host(target, "one", says)).expect("write");
        let (files, counts) = build_with(&root, "cache", &args);
        assert_eq!(
            differing(&files, &clean(&root, &args)),
            Vec::<PathBuf>::new()
        );
        // an application for JavaScript imports the file where it is
        // and one for Go has its code in the package of the module
        let text = host(target, "one", says);
        let code = text.trim_start_matches("package main");
        let copied = (files.values()).any(|bytes| String::from_utf8_lossy(bytes).contains(code));
        assert_eq!(copied, read > 0, "{:?}", files.keys());
        ["modules summarized", "units emitted"].map(|label| counts[label])
    };
    let [modules, units] = after("first");
    assert!(modules > read && units > read);
    assert_eq!(after("second"), [read, read]);

    // a file that goes is missed as a build that never saw it misses it
    fs::remove_file(&file).expect("remove");
    let said = |cache: &str| {
        let out = run(&root, cache, &args);
        let stderr = String::from_utf8(out.stderr).expect("text");
        let events = stderr
            .lines()
            .map(|line| serde_json::from_str::<serde_json::Value>(line).expect("an event"));
        let said: Vec<_> = events.filter(|e| e["type"] == "diagnostic").collect();
        (out.status.success(), said)
    };
    let missed = said("cache");
    // only a build that reads the file tells that it is gone
    assert_eq!((missed.0, missed.1.is_empty()), (read == 0, read == 0));
    for name in [".flick", "dist"] {
        fs::remove_dir_all(root.join("app").join(name)).expect("the builds kept");
    }
    assert_eq!(missed, said("never"));
    after("third");
}

#[test]
fn an_edited_js_file_emits_no_module() {
    edited("js", "mjs", 0);
}

#[test]
#[ignore = "needs Go"]
fn an_edited_go_file_emits_the_module_that_binds_it() {
    edited("go", "go", 1);
}
