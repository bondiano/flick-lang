//! A build after an edit gives what a clean build of the same text gives, two
//! clean builds give one result, and its record names all of it.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

use flick_backend::{Profile, TargetRequest, sha256};
use serde::Deserialize;

use super::{has_llvm_tools, repo_root, run_flick, temp_dir};

const JS: &[&str] = &["--target", "js", "--profile", "debug"];
const JS_RELEASE: &[&str] = &["--target", "js", "--profile", "release"];
const DEBUG: &[&str] = &["--target", "native", "--profile", "debug"];
const NO_LINES: &[&str] = &[
    "--target",
    "native",
    "--profile",
    "release",
    "--debug-info",
    "none",
];
const WASM32: &[&str] = &[
    "--target",
    "native",
    "--triple",
    "wasm32-unknown-unknown",
    "--profile",
    "release",
    "--debug-info",
    "none",
];

/// A program that prints the lines it calls from.
fn call_site() -> String {
    fs::read_to_string(repo_root().join("tests/run/codegen/call_site.fl")).expect("the case")
}

fn project(root: &Path) {
    fs::create_dir_all(root.join("src/App")).expect("src dir");
    fs::write(
        root.join("flick.toml"),
        "schema-version = 1\n[project]\nkind = \"app\"\nentry = \"App.Main\"\n[tools]\n\"flick/native\" = [\"opt\", \"llc\", \"clang\", \"wasm-ld\"]\n[dependencies]\nstd = \"0.5.0\"\n",
    )
    .expect("manifest");
}

/// The files of a build of `text` at `root`, by their paths.
fn built(root: &Path, text: &str, args: &[&str]) -> BTreeMap<String, Vec<u8>> {
    fs::write(root.join("src/App/Main.fl"), text).expect("main");
    let args = [&["build"], args].concat();
    let build = run_flick(root, &root.join("xdg"), &args);
    let said = String::from_utf8_lossy(&build.stderr);
    assert!(build.status.success(), "{args:?}:\n{said}");
    let mut files = BTreeMap::new();
    let mut dirs = vec![root.join("dist")];
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(dir).expect("a directory of the output") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                dirs.push(path);
            } else {
                let bytes = fs::read(&path).expect("a file of the output");
                files.insert(path.display().to_string(), bytes);
            }
        }
    }
    files
}

/// Leaves of the project only its sources, with no cache of any kind.
fn forget(root: &Path) {
    for dir in ["dist", ".flick", "xdg"] {
        fs::remove_dir_all(root.join(dir)).expect("a directory of an earlier build");
    }
}

fn differing<'a>(
    one: &'a BTreeMap<String, Vec<u8>>,
    other: &'a BTreeMap<String, Vec<u8>>,
) -> Vec<&'a str> {
    (one.keys().chain(other.keys()))
        .filter(|path| one.get(*path) != other.get(*path))
        .map(String::as_str)
        .collect()
}

#[test]
fn a_build_after_an_edit_of_a_comment_is_a_clean_build() {
    if !has_llvm_tools() {
        return;
    }
    let small = "module App.Main exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n";
    let cases = [
        (NO_LINES, call_site()),
        (DEBUG, call_site()),
        (WASM32, call_site()),
        (&["--target", "wasm"], small.to_owned()),
    ];
    for (args, text) in cases {
        let root = temp_dir("comment-edit");
        project(&root);
        built(&root, &text, args);
        // one more line, then a longer comment that moves no line
        for comment in ["// short", "// a longer one"] {
            let edited = format!("{comment}\n{text}");
            let after = built(&root, &edited, args);
            if args == NO_LINES {
                let program = Command::new(root.join("dist/flick-main")).output();
                let printed = program.expect("the program runs").stdout;
                let printed = String::from_utf8_lossy(&printed);
                let first = (text.lines().position(|line| line == "  say here")).expect("a call");
                let place = format!("App.Main:{} in App.Main.main", first + 2);
                assert_eq!(printed.lines().next(), Some(place.as_str()));
            }
            forget(&root);
            let clean = built(&root, &edited, args);
            assert_eq!(differing(&after, &clean), [""; 0], "{args:?} {comment}");
        }
        fs::remove_dir_all(&root).expect("the project");
    }
}

/// The runtime and the C files of a project are compiled in folders with
/// random names.
#[test]
fn two_clean_builds_with_debug_information_are_one() {
    if !has_llvm_tools() {
        return;
    }
    let root = temp_dir("two-clean");
    project(&root);
    let manifest = root.join("flick.toml");
    let text = fs::read_to_string(&manifest).expect("the manifest");
    fs::write(&manifest, text + "[target.native]\nstubs = [\"stub.c\"]\n").expect("manifest");
    fs::write(root.join("stub.c"), "int stub(int x) { return x + 1; }\n").expect("stub");
    let first = built(&root, &call_site(), DEBUG);
    forget(&root);
    let second = built(&root, &call_site(), DEBUG);
    assert_eq!(differing(&first, &second), [""; 0]);
    fs::remove_dir_all(&root).expect("the project");
}

#[derive(Deserialize)]
struct Record {
    program: String,
    target: TargetRequest,
    files: Vec<File>,
}

#[derive(Deserialize)]
struct File {
    path: String,
    size: usize,
    sha256: String,
}

/// The record of a build at `root`, which lists each of its other `files`.
fn record(root: &Path, files: &BTreeMap<String, Vec<u8>>) -> Record {
    let dist = root.join("dist");
    let at = |path: &str| dist.join(path).display().to_string();
    let own = at(".flick-backend.cbor");
    let record: Record = ciborium::from_reader(&files[&own][..]).expect("a record");
    let listed: BTreeMap<_, _> = (record.files.iter())
        .map(|file| (at(&file.path), (file.size, file.sha256.clone())))
        .collect();
    let written: BTreeMap<_, _> = (files.iter())
        .filter(|(path, _)| **path != own)
        .map(|(path, bytes)| (path.clone(), (bytes.len(), sha256(bytes))))
        .collect();
    assert_eq!(listed, written);
    record
}

#[test]
fn the_records_of_a_program_for_two_targets_name_one_root() {
    if !has_llvm_tools() {
        return;
    }
    let root = temp_dir("records");
    project(&root);
    let program = |text: &str| {
        let [js, release, native] = [JS, JS_RELEASE, DEBUG].map(|args| {
            let files = built(&root, text, args);
            record(&root, &files)
        });
        assert_eq!(js.target.environment.backend, "js");
        assert_eq!(native.target.environment.backend, "native");
        assert_eq!(js.target.profile, Profile::Debug);
        assert_eq!(release.target.profile, Profile::Release);
        assert_eq!(js.program, release.program);
        assert_eq!(js.program, native.program);
        js.program
    };
    let text = call_site();
    let first = program(&text);
    assert_ne!(first, program(&format!("// a comment\n{text}")));
    assert_ne!(first, program(&text.replace("\"first\"", "\"third\"")));
    assert_eq!(first, program(&text));
    fs::remove_dir_all(&root).expect("the project");
}
