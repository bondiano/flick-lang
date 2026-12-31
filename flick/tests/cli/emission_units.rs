//! A debug build emits again only the modules an edit reaches, and writes
//! the files a clean build writes.

use crate::common;

#[path = "emission_units/go.rs"]
mod go;

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use common::project;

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

/// What `--timings` counted of the emission, by the end of its label, and how
/// often the build read the whole built-in library.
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

fn build_with(root: &Path, cache: &str, args: &[&str]) -> (Files, Counts) {
    let app = root.join("app");
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["build", "--profile", "debug", "--timings"])
        .args(args)
        .args(["--diagnostics", "json"])
        .current_dir(&app)
        .env("XDG_CACHE_HOME", root.join(cache))
        .env_remove("FLICK_STORE")
        .output()
        .expect("flick runs");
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
    let whole = (timings["phases"].as_array().into_iter().flatten())
        .filter(|p| p["label"] == "built-in modules read from indexed cache");
    counts.insert("library reads".into(), whole.count() as u64);
    let mut files = BTreeMap::new();
    let mut dirs = vec![app.join("dist")];
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(&dir).expect("the output") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                dirs.push(path);
            } else {
                let bytes = fs::read(&path).expect("a file");
                files.insert(path, bytes);
            }
        }
    }
    (files, counts)
}

#[test]
fn an_edit_emits_the_modules_it_reaches_and_the_files_of_a_clean_build() {
    let root = app("emission-units");
    let (_, cold) = build(&root, "cache");
    assert_eq!(cold["modules summarized"], cold["modules"]);
    assert_eq!(cold["units emitted"], cold["units"]);

    // the build after `edit`: how many modules it summarized, plans it made
    // and units it emitted
    let mut clean = 0;
    let mut after = |file: &str, text: &str| {
        fs::write(root.join("app/src/App").join(file), text).expect("write");
        let (files, counts) = build(&root, "cache");
        clean += 1;
        let (expected, _) = build(&root, &format!("clean-{clean}"));
        assert_eq!(
            differing(&files, &expected),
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
    let (_, cold) = build(&root, "cache");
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
    let (files, again) = build(&root, "cache");
    assert_eq!(again, cold);
    assert_eq!(
        differing(&files, &build(&root, "clean").0),
        Vec::<PathBuf>::new()
    );
}
