//! A library in a directory of the user: its modules are checked one by one,
//! as those of the project are, and another project takes them.

use std::fs;
use std::path::PathBuf;

use super::{APP, GEO, LIB, MAIN, SHIFT, files, flick};
use crate::common::project;
use crate::module_store::reasons_in;

/// Two projects, `app` and `web`, that use the library in `lib`.
fn two_projects(name: &str) -> PathBuf {
    let app = APP.replace("DEPENDENCY", "{ path = \"../lib\" }");
    project(
        name,
        &[
            ("app/flick.toml", &app),
            ("app/src/App/Main.fl", MAIN),
            ("web/flick.toml", &app),
            ("web/src/App/Main.fl", &format!("{MAIN}\n// of `web`\n")),
            ("lib/flick.toml", LIB),
            ("lib/src/Geo.fl", GEO),
            ("lib/src/Geo/Shift.fl", SHIFT),
        ],
    )
}

#[test]
fn an_edit_of_a_library_checks_only_what_it_reaches() {
    let root = two_projects("package-cache-directory");
    let shift = root.join("lib/src/Geo/Shift.fl");
    let checked = |app: &str| {
        let mut all = reasons_in(&root, app, None);
        all.retain(|module| !module.ends_with(": taken from the store"));
        all
    };
    let none: [&str; 0] = [];
    assert_eq!(checked("app").len(), 3, "the first check");
    assert_eq!(checked("app"), none, "nothing changed");
    let own = ["App.Main: no earlier entry"];
    assert_eq!(checked("web"), own, "the library as `app` checked it");

    fs::write(&shift, SHIFT.replace("1.0", "2.0")).expect("write");
    let body = ["Geo.Shift: source"];
    assert_eq!(checked("app"), body, "a body");
    let more = SHIFT.replace("(by)", "(by, to)") + "\nto : Float\nlet to = 1.0\n";
    fs::write(&shift, more).expect("write");
    assert_eq!(checked("app"), body, "a value that no module names");
    let int = SHIFT.replace("Float -> Float", "Int -> Int");
    fs::write(&shift, int.replace("1.0", "1")).expect("write");
    let reached = checked("app");
    assert!(reached.len() >= 2, "a value of another type: {reached:?}");
    fs::write(&shift, SHIFT).expect("write");
    assert_eq!(checked("app"), none, "as it was at first");
}

#[test]
fn a_build_after_an_edit_of_a_library_is_the_build_from_sources() {
    let root = two_projects("package-cache-directory-build");
    let build = |cache: &str, out: &str| {
        let _ = fs::remove_dir_all(root.join("app/.flick"));
        assert_eq!(
            flick(&root, cache, &["build", "--out-dir", out]),
            Some(0),
            "{out}"
        );
        files(&root.join("app").join(out))
    };
    let first = build("cache", "first");
    assert_eq!(flick(&root, "cache", &["check"]), Some(0));
    let shift = root.join("lib/src/Geo/Shift.fl");
    fs::write(&shift, SHIFT.replace("1.0", "2.0")).expect("write");
    assert_eq!(flick(&root, "cache", &["check"]), Some(0));
    let edited = build("cache", "edited");
    assert_ne!(edited, first);
    assert_eq!(edited, build("clean", "clean"));
}
