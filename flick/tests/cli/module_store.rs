//! The project's own modules saved between processes: a check or build
//! takes a module from the saved ones while everything its checking reads
//! stays the same, and checks it again otherwise.

use crate::common;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use common::project;

pub const APP: &str = concat!(
    "schema-version = 1

[project]
kind = \"app\"
entry = \"App.Main\"
",
    crate::std_without_prelude!()
);

// what the compiler's own plugin derives is part of the text a key holds
const BASE: &str = "module App.Base exposing (x, Point(..))\n\ntype Point = Point Float Float\n  deriving Eq, Show, Schema\n\nx : Float\nlet x = 1.0\n";

const MAIN: &str = "module App.Main exposing (main)

import App.Base exposing (x)
import Host
import Platform

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line (show (x + 1.0))
";

/// How many texts a run that said `out` parsed.
fn parsed(out: &str) -> usize {
    (out.lines())
        .filter(|line| line.ends_with(" frontend parse"))
        .count()
}

/// `flick args` in `root/app` with the cache directory of `root`: the exit
/// code, the output, and how many modules the run checked.
fn flick(root: &Path, args: &[&str]) -> (Option<i32>, String, usize) {
    flick_with(root, args, None)
}

/// [`flick`] with a `std` of its own.
fn flick_with(root: &Path, args: &[&str], std: Option<&Path>) -> (Option<i32>, String, usize) {
    flick_in(root, "app", args, std)
}

/// [`flick_with`] in the project `root/app`.
fn flick_in(
    root: &Path,
    app: &str,
    args: &[&str],
    std: Option<&Path>,
) -> (Option<i32>, String, usize) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_flick"));
    if let Some(std) = std {
        command.env("FLICK_STD_PATH", std);
    }
    let out = command
        .arg("--timings")
        .args(args)
        .current_dir(root.join(app))
        .env("XDG_CACHE_HOME", root.join("cache"))
        .env("NO_COLOR", "1")
        .output()
        .expect("flick runs");
    let stderr = String::from_utf8_lossy(&out.stderr);
    let checked = (stderr.lines())
        .filter_map(|l| {
            l.strip_prefix("Slowest of ")?
                .strip_suffix(" modules checked")
        })
        .map(|n| n.parse::<usize>().expect("a count"))
        .sum();
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    (out.status.code(), format!("{stdout}{stderr}"), checked)
}

/// A project of two modules in a directory of its own, `name`.
fn app(name: &str) -> PathBuf {
    project(
        name,
        &[
            ("app/flick.toml", APP),
            ("app/src/App/Base.fl", BASE),
            ("app/src/App/Main.fl", MAIN),
        ],
    )
}

#[test]
fn a_saved_module_serves_the_next_process_until_what_it_read_changes() {
    let root = app("module-store");
    let base = root.join("app/src/App/Base.fl");
    let check = |what: &str, status: i32, checked: usize| {
        let (code, out, count) = flick(&root, &["check"]);
        assert_eq!((code, count), (Some(status), checked), "{what}: {out}");
        out
    };
    let out = check("the first", 0, 2);
    assert_eq!(parsed(&out), 2, "{out}");
    // `Base` derives, so its plugin reads the declarations in every run
    let out = check("nothing changed", 0, 0);
    assert_eq!(parsed(&out), 1, "{out}");
    fs::write(&base, BASE.replace("x = 1.0", "x = 2.0")).expect("write");
    check("a body, the interface as it was", 0, 1);
    let string = BASE.replace("x : Float", "x : String");
    fs::write(&base, string.replace("x = 1.0", "x = \"one\"")).expect("write");
    let out = check("another type of an export", 1, 2);
    assert!(out.contains("Main.fl"), "the importer reports it: {out}");
    fs::write(&base, BASE).expect("write");
    check("the text saved before", 0, 0);

    // what cannot be read back is checked again; the entry of the project is
    // read in every run
    let damage = |part| {
        let files = common::module_cache_files(&root.join("cache"), part);
        assert!(!files.is_empty(), "{part}");
        for file in files {
            fs::write(file, "{").expect("write");
        }
    };
    damage(common::OBJECTS);
    check("the interface of the entry", 0, 2);
    check("kept again", 0, 0);
    damage(common::GRAPHS);
    check("nothing tells what was read", 0, 2);
}

/// A module with a warning is saved with it: the next process checks
/// nothing and says the same, at the same place.
#[test]
fn a_saved_module_says_its_warnings_again() {
    let root = app("module-store-warnings");
    let base = root.join("app/src/App/Base.fl");
    fs::write(&base, format!("{BASE}\nlet unused = 1\n")).expect("write");
    let said = |strict: bool| {
        let args = ["check", "--warnings-as-errors"];
        let (code, out, checked) = flick(&root, &args[..=usize::from(strict)]);
        let report = out.split("Timings").next().unwrap_or("").to_owned();
        (code, report, checked)
    };
    let (code, first, checked) = said(false);
    assert_eq!((code, checked), (Some(0), 2), "{first}");
    assert!(
        first.contains("unused") && first.contains("Base.fl:"),
        "{first}"
    );
    assert_eq!(said(false), (Some(0), first, 0));
    let (code, strict, checked) = said(true);
    assert_eq!((code, checked), (Some(1), 0), "{strict}");
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn a_build_takes_the_modules_saved_with_their_ir() {
    let root = app("module-store-run");
    assert_eq!(flick(&root, &["check"]).2, 2);
    // a check lowers nothing, so a build takes none of its modules; a later
    // build, after an edit, takes the others with their IR
    let (code, out, count) = flick(&root, &["run"]);
    assert_eq!((code, count), (Some(0), 2), "{out}");
    assert!(out.contains("2\n"), "{out}");
    let main = root.join("app/src/App/Main.fl");
    fs::write(&main, MAIN.replace("x + 1.0", "x + 2.0")).expect("write");
    let (code, out, count) = flick(&root, &["run"]);
    assert_eq!((code, count), (Some(0), 1), "{out}");
    assert!(out.contains("3\n"), "{out}");
}

/// What `--timings` says the module cache did with each module of a check,
/// as `module: reason`, in the order of their names.
pub fn reasons(root: &Path, std: Option<&Path>) -> Vec<String> {
    reasons_in(root, "app", std)
}

/// [`reasons`] of the project `root/app`.
pub fn reasons_in(root: &Path, app: &str, std: Option<&Path>) -> Vec<String> {
    let (_, out, _) = flick_in(root, app, &["check", "--diagnostics", "json"], std);
    let timings: serde_json::Value = (out.lines())
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .find(|event| event["type"] == "timings")
        .expect("a timings event");
    (timings["module-cache"]
        .as_array()
        .expect("the module cache"))
    .iter()
    .map(|m| {
        format!(
            "{}: {}",
            m["module"].as_str().unwrap_or(""),
            m["reason"].as_str().unwrap_or("")
        )
    })
    .collect()
}

#[test]
fn timings_say_why_each_module_was_checked_again() {
    let root = app("module-store-reasons");
    let base = root.join("app/src/App/Base.fl");
    assert_eq!(
        reasons(&root, None),
        ["App.Base: no earlier entry", "App.Main: no earlier entry"]
    );
    assert_eq!(
        reasons(&root, None),
        [
            "App.Base: taken from the store",
            "App.Main: taken from the store"
        ]
    );
    fs::write(&base, BASE.replace("x = 1.0", "x = 2.0")).expect("write");
    assert_eq!(
        reasons(&root, None),
        ["App.Base: source", "App.Main: taken from the store"]
    );
    let exported = BASE.replace("exposing (x,", "exposing (x, y,");
    let more = format!("{exported}\ny : Float\nlet y = 2.0\n");
    fs::write(&base, &more).expect("write");
    assert_eq!(
        reasons(&root, None),
        ["App.Base: source", "App.Main: taken from the store"],
        "`App.Main` has no name `y`"
    );
    let typed = more.replace("exposing (x, y,", "exposing (x, y, Z,");
    fs::write(&base, format!("{typed}\ntype Z =\n  | Z\n")).expect("write");
    assert_eq!(
        reasons(&root, None),
        ["App.Base: source", "App.Main: import App.Base ← source"],
        "a type may matter to who does not name it"
    );
}

/// What a damage leaves of the files, given in their order.
type Damage<'a> = &'a dyn Fn(&[Vec<u8>]) -> Vec<Vec<u8>>;

/// A saved value whose text changed but still parses, values and graphs cut
/// short and ones saved under other names: the modules that need them are
/// checked again, the build writes what the first build wrote, and the next
/// one takes all from the store.
#[test]
fn a_damaged_saved_module_is_checked_again() {
    let base = BASE.replace("exposing (x,", "exposing (x, label,")
        + "\nlabel : String\nlet label = \"AAAAMARK\"\n";
    let root = project(
        "module-store-damaged",
        &[
            ("app/flick.toml", APP),
            ("app/src/App/Base.fl", &base),
            ("app/src/App/Main.fl", MAIN),
        ],
    );
    let app = root.join("app");
    let build = || {
        // the build cache would answer before the module cache
        let _ = fs::remove_dir_all(app.join(".flick"));
        let _ = fs::remove_dir_all(app.join("dist"));
        let (code, out, checked) = flick(&root, &["build"]);
        let js = fs::read_to_string(app.join("dist/App/Base.js")).expect("built JS");
        (code, checked, js, out)
    };
    let (code, checked, clean, out) = build();
    assert_eq!((code, checked), (Some(0), 2), "{out}");
    assert!(clean.contains("AAAAMARK"), "{clean}");
    assert_eq!(build().1, 0, "both taken from the store");
    let mark = b"AAAAMARK";
    let flipped = |bytes: &[u8]| {
        let mut bytes = bytes.to_vec();
        if let Some(at) = bytes.windows(mark.len()).position(|w| w == mark) {
            bytes[at..at + mark.len()].copy_from_slice(b"BBBBMARK");
        }
        bytes
    };
    let half = |bytes: &[u8]| bytes[..bytes.len() / 2].to_vec();
    // each damage, how many modules it checks again and what refuses it
    let damages: [(&str, &str, Damage<'_>, usize, &str); 5] = [
        (
            "a value changed",
            common::OBJECTS,
            &|files| files.iter().map(|b| flipped(b)).collect(),
            1,
            "store object",
        ),
        (
            "values cut short",
            common::OBJECTS,
            &|files| files.iter().map(|b| half(b)).collect(),
            2,
            "store object",
        ),
        (
            "values misfiled",
            common::OBJECTS,
            &|files| [&files[1..], &files[..1]].concat(),
            2,
            "store object",
        ),
        (
            "a graph changed",
            common::GRAPHS,
            &|files| {
                (files.iter())
                    .map(|b| [&b[..40], &[b[40] ^ 1], &b[41..]].concat())
                    .collect()
            },
            2,
            "module-graph-v1",
        ),
        (
            "a graph cut short",
            common::GRAPHS,
            &|files| files.iter().map(|b| half(b)).collect(),
            2,
            "module-graph-v1",
        ),
    ];
    for (what, part, damage, rechecked, refused) in damages {
        let saved = common::module_cache_files(&root.join("cache"), part);
        let whole: Vec<Vec<u8>> = saved.iter().map(|p| fs::read(p).expect("saved")).collect();
        for (path, bytes) in saved.iter().zip(damage(&whole)) {
            fs::write(path, bytes).expect("a damaged entry");
        }
        let (code, checked, js, out) = build();
        assert_eq!(
            (code, checked, &js),
            (Some(0), rechecked, &clean),
            "{what}: {out}"
        );
        assert!(
            out.contains(&format!("Rejected as damaged: {refused} ")),
            "{what}: {out}"
        );
        let (code, checked, js, out) = build();
        assert_eq!((code, checked, &js), (Some(0), 0, &clean), "{what}: {out}");
    }
}
