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
fn a_project_takes_a_library_it_starts_to_use_from_those_that_had_it() {
    let root = two_projects("package-cache-directory-later");
    let main = root.join("web/src/App/Main.fl");
    let uses = fs::read_to_string(&main).expect("a module");
    let alone = (uses.replace("import Geo exposing (origin, shifted)\n", ""))
        .replace("(shifted origin).x", "1.0");
    fs::write(&main, alone).expect("write");
    let checked = |app: &str| {
        let mut all = reasons_in(&root, app, None);
        all.retain(|module| !module.ends_with(": taken from the store"));
        all
    };
    assert_eq!(checked("web"), ["App.Main: no earlier entry"]);
    assert_eq!(checked("app").len(), 3, "the library too");
    fs::write(&main, uses).expect("write");
    assert_eq!(checked("web"), ["App.Main: source"], "not the library");
}

/// What a run of `app` finds of the modules it uses leaves what `web` found
/// of the others.
#[test]
fn projects_that_use_parts_of_a_library_share_all_of_it() {
    let root = two_projects("package-cache-directory-parts");
    let only = |app: &str, module: &str, value: &str| {
        let text = (MAIN.replace("import Geo exposing (origin, shifted)", module))
            .replace("(shifted origin).x", value);
        fs::write(root.join(app).join("src/App/Main.fl"), text).expect("write");
    };
    let more = "module Geo.More exposing (more)\n\nmore : Float\nlet more = 3.0\n";
    fs::write(root.join("lib/src/Geo/More.fl"), more).expect("write");
    let checked = |app: &str| {
        let mut all = reasons_in(&root, app, None);
        all.retain(|module| !module.ends_with(": taken from the store"));
        all
    };
    only("web", "import Geo.More exposing (more)", "more");
    let own = "App.Main: no earlier entry";
    assert_eq!(checked("web"), [own, "Geo.More: no earlier entry"]);
    assert_eq!(checked("app").len(), 3);
    let app = fs::read(root.join("app/flick.toml")).expect("a manifest");
    for (path, text) in [("flick.toml", app), ("src/App/Main.fl", Vec::new())] {
        let to = root.join("third").join(path);
        fs::create_dir_all(to.parent().expect("a directory")).expect("a directory");
        fs::write(to, text).expect("write");
    }
    let both = "import Geo exposing (origin, shifted)\nimport Geo.More exposing (more)";
    only("third", both, "(shifted origin).x + more");
    assert_eq!(checked("third"), [own]);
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
