//! A debug build emits again only the modules an edit reaches, and writes
//! the files a clean build writes.

use crate::common;

#[path = "emission_units/foreign.rs"]
mod foreign;
#[path = "emission_units/go.rs"]
mod go;
#[path = "emission_units/go_release.rs"]
mod go_release;
#[path = "emission_units/release.rs"]
mod release;
#[path = "emission_units/stored.rs"]
mod stored;
#[cfg(feature = "vm")]
#[path = "emission_units/vm.rs"]
mod vm;

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use common::{files_under, project};

const APP: &str = concat!(
    "schema-version = 1

[project]
kind = \"app\"
entry = \"App.Main\"

[build]
target = \"js\"
",
    crate::std_without_prelude!()
);

const BASE: &str = "module App.Base exposing (x, twice)

x : Float
let x = 1.0

twice : Float -> Float
let twice n = n * 2.0
";

const OTHER: &str = "module App.Other exposing (greeting)

greeting : String
let greeting = \"hello\"
";

const MAIN: &str = "module App.Main exposing (main)

import App.Base exposing (x, twice)
import App.Other exposing (greeting)
import Host
import Platform

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line \"\\{greeting} \\{show (twice x)}\"
";

fn app(name: &str) -> PathBuf {
    project(
        name,
        &[
            ("app/flick.toml", APP),
            ("app/src/App/Base.fl", BASE),
            ("app/src/App/Other.fl", OTHER),
            ("app/src/App/Main.fl", MAIN),
        ],
    )
}

/// What `--timings` counted of the emission, by the end of its label, how many
/// modules the build took from the store, and how often it read the whole
/// built-in library and generated the whole program.
type Counts = BTreeMap<String, u64>;

type Files = BTreeMap<PathBuf, Vec<u8>>;

/// The files only one of two builds has, or that differ.
fn differing(one: &Files, other: &Files) -> Vec<PathBuf> {
    (one.keys().chain(other.keys()))
        .filter(|path| one.get(*path) != other.get(*path))
        .cloned()
        .collect()
}

/// The files of a debug build of `root/app` with the caches in `cache`.
fn build(root: &Path, cache: &str) -> (Files, Counts) {
    build_with(root, cache, &[])
}

/// A debug build, unless `args` name another profile.
fn run(root: &Path, cache: &str, args: &[&str]) -> Output {
    let debug = (!args.contains(&"--profile")).then_some(["--profile", "debug"]);
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["build", "--timings"])
        .args(debug.into_iter().flatten())
        .args(args)
        .args(["--diagnostics", "json"])
        .current_dir(root.join("app"))
        .env("XDG_CACHE_HOME", root.join(cache))
        // Go's own, by the content of what it compiles
        .env("GOCACHE", root.join("go-build"))
        .env_remove("FLICK_STORE")
        .output()
        .expect("flick runs")
}

fn build_with(root: &Path, cache: &str, args: &[&str]) -> (Files, Counts) {
    let out = run(root, cache, args);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stderr}");
    let timings: serde_json::Value = (stderr.lines())
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .find(|event| event["type"] == "timings")
        .expect("a timings event");
    let mut counts: Counts = (timings["counters"].as_array().into_iter().flatten())
        .filter_map(|c| {
            let label = c["label"].as_str()?.strip_prefix("emission ")?;
            Some((label.to_owned(), c["count"].as_u64()?))
        })
        .collect();
    let phases = |label: &str| {
        let all = timings["phases"].as_array().into_iter().flatten();
        let named = all.filter(|p| p["label"].as_str().is_some_and(|l| l.starts_with(label)));
        named.count() as u64
    };
    let reads = phases("built-in modules read from indexed cache");
    counts.insert("library reads".into(), reads);
    let modules = timings["module-cache"].as_array().into_iter().flatten();
    let stored = modules.filter(|m| m["reason"] == "taken from the store");
    counts.insert("modules stored".into(), stored.count() as u64);
    counts.insert("generations".into(), phases("backend generate #1 ("));
    (written(root), counts)
}

/// The files of a build of `root/app` that knows of no earlier one: neither
/// by a cache directory, nor by what the project keeps of its builds, which
/// would answer for it, nor by the files they wrote. Those are put back.
fn clean(root: &Path, args: &[&str]) -> Files {
    let (app, aside) = (root.join("app"), root.join("aside"));
    let _ = fs::remove_dir_all(root.join("clean"));
    fs::create_dir(&aside).expect("a directory");
    let kept = [".flick", "dist"];
    for name in kept {
        fs::rename(app.join(name), aside.join(name)).expect("set aside");
    }
    let (files, counts) = build_with(root, "clean", args);
    let emitted = counts.get("units emitted");
    assert_eq!(emitted, counts.get("units"), "{counts:?}");
    assert!(
        emitted.is_some() || counts["generations"] == 1,
        "{counts:?}"
    );
    for name in kept {
        fs::remove_dir_all(app.join(name)).expect("built");
        fs::rename(aside.join(name), app.join(name)).expect("put back");
    }
    fs::remove_dir(aside).expect("empty");
    files
}

/// The files of the last build of `root/app`.
fn written(root: &Path) -> Files {
    let files = files_under(&root.join("app/dist")).into_iter();
    files
        .map(|path| (path.clone(), fs::read(path).expect("a file")))
        .collect()
}

#[test]
fn an_edit_emits_the_modules_it_reaches_and_the_files_of_a_clean_build() {
    let root = app("emission-units");
    let (_, cold) = build(&root, "cache");
    assert_eq!(cold["modules summarized"], cold["modules"]);
    assert_eq!(cold["units emitted"], cold["units"]);

    // the build after `edit`: how many modules it summarized, plans it made
    // and units it emitted
    let after = |file: &str, text: &str| {
        fs::write(root.join("app/src/App").join(file), text).expect("write");
        let (files, counts) = build(&root, "cache");
        assert_eq!(
            differing(&files, &clean(&root, &[])),
            Vec::<PathBuf>::new(),
            "{file}"
        );
        assert_eq!(counts["library reads"], 0, "{file}");
        ["modules summarized", "plans made", "units emitted"].map(|label| counts[label])
    };
    // a body: its importers know no more of it than before
    let body = BASE.replace("n * 2.0", "n * 3.0");
    assert_eq!(after("Base.fl", &body), [1, 0, 1]);
    let again = BASE.replace("n * 2.0", "n * 4.0");
    assert_eq!(after("Base.fl", &again), [1, 0, 1]);
    // a body that reaches a built-in module the program had no part of: a
    // new plan, and the modules whose part of it changed
    let reaching = (MAIN.replace("import Platform", "import Platform\nimport String"))
        .replace("{greeting}", "{String.join \", \" [greeting, greeting]}");
    let [summarized, planned, emitted] = after("Main.fl", &reaching);
    assert_eq!((summarized, planned), (2, 1));
    assert!((2..cold["units"]).contains(&emitted), "{emitted}");
}

#[test]
fn a_damaged_pack_is_made_again() {
    let root = app("emission-units-damaged");
    let (_, mut cold) = build(&root, "cache");
    let mut objects = vec![root.join("cache/flick/pkg/cas/v1")];
    let mut damaged = 0;
    while let Some(dir) = objects.pop() {
        for entry in fs::read_dir(&dir).expect("the store") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                objects.push(path);
            } else if fs::metadata(&path).is_ok_and(|m| m.len() > 0) {
                fs::write(&path, "{").expect("write");
                damaged += 1;
            }
        }
    }
    assert!(damaged > 0);
    let base = root.join("app/src/App/Base.fl");
    fs::write(&base, BASE.replace("n * 2.0", "n * 3.0")).expect("write");
    let (files, mut again) = build(&root, "cache");
    // the modules are in a store of their own
    let stored = [&mut cold, &mut again].map(|counts| counts.remove("modules stored"));
    assert_eq!(stored, [Some(0), Some(2)]);
    assert_eq!(again, cold);
    assert_eq!(differing(&files, &clean(&root, &[])), Vec::<PathBuf>::new());
}

#[test]
fn an_edit_is_one_unit_for_one_backend_and_the_program_for_another() {
    let root = app("emission-units-two-sizes");
    let write = |file: &str, text: &str| {
        fs::write(root.join("app/src/App").join(file), text).expect("write");
    };
    let base = BASE.replace("Float", "Int").replace(".0", "");
    write("Base.fl", &base);
    let main = MAIN.split("import App.Other").next().expect("the start");
    write(
        "Main.fl",
        &format!("{main}\nmain : Unit -> Unit\nlet main () =\n  let _ = twice x\n  ()\n"),
    );
    // how many units and how many whole programs a build emitted
    let emitted = |target: &str| {
        let (files, counts) = build_with(&root, "cache", &["--target", target]);
        let units = counts.get("units emitted").copied();
        (files, (units, counts["generations"]))
    };
    let (_, (units, whole)) = emitted("js");
    assert!(units.is_some_and(|units| units > 1) && whole == 0);
    // another target has actions of its own, and leaves those of the first
    assert_eq!(emitted("wasm").1, (None, 1));
    assert_eq!(emitted("js").1, (None, 0));

    write("Base.fl", &base.replace("n * 2", "n * 3"));
    for (target, ran) in [("js", (Some(1), 0)), ("wasm", (None, 1))] {
        let (files, counted) = emitted(target);
        assert_eq!(counted, ran, "{target}");
        let clean = clean(&root, &["--target", target]);
        assert_eq!(differing(&files, &clean), Vec::<PathBuf>::new());
    }
}

#[test]
fn a_generation_that_fails_leaves_the_build_before_it() {
    let root = app("emission-units-failing");
    let (before, _) = build(&root, "cache");
    let base = root.join("app/src/App/Base.fl");
    fs::write(&base, BASE.replace("n * 2.0", "n * 3.0")).expect("write");
    // a call for the edited unit runs out and is refused, and then the
    // generation of the whole program runs out too
    let out = run(&root, "cache", &["--backend-fuel", "1"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{stderr}");
    assert!(stderr.contains("ran out of its fuel"), "{stderr}");
    assert_eq!(differing(&written(&root), &before), Vec::<PathBuf>::new());

    let (after, counts) = build(&root, "cache");
    assert_eq!(counts["units emitted"], 1);
    assert_eq!(differing(&after, &clean(&root, &[])), Vec::<PathBuf>::new());
}
