//! The modules of libraries saved between runs: a check or build takes a
//! library from the saved modules while its sources, the compiler and the
//! project's configuration stay the same, and checks it again otherwise.

#[path = "package_cache/conversions.rs"]
mod conversions;
#[path = "package_cache/directories.rs"]
mod directories;
#[path = "package_cache/faults.rs"]
mod faults;
#[path = "package_cache/inline_hints.rs"]
mod inline_hints;
#[path = "package_cache/local_storage.rs"]
mod local_storage;
#[path = "package_cache/official.rs"]
mod official;
#[path = "package_cache/replica.rs"]
mod replica;
#[path = "package_cache/templates.rs"]
mod templates;

#[path = "package_cache/variance.rs"]
mod variance;

use crate::common;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use common::project;
use flick_core::build::go::executable;
use flick_core::build::runner_path;
use flick_core::iface::IFACE_VERSION;
use flick_core::ir::identity::{ContentId, ContentStore, DirectoryHost};
use flick_core::project::CachedModule;
use flick_core::project::config::MAIN_ENTRY;
use serde_json::{Value, json};

const APP: &str = concat!(
    "schema-version = 1

[tools]
\"flick/go\" = [\"go\"]

[project]
kind = \"app\"
entry = \"App.Main\"

",
    crate::std_without_prelude!(),
    "geo = DEPENDENCY\n"
);

const FETCHED: &str = "{ git = \"https://example.com/geo\", tag = \"v1.0.0\", subdir = \"lib\" }";

const MAIN: &str = "module App.Main exposing (main, start)

import Host
import Platform
import Geo exposing (origin, shifted)

start : Float
let start = (shifted origin).x

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line (show start)
";

const LIB: &str = "schema-version = 1

[package]
name = \"geo\"
version = \"1.0.0\"

[project]
kind = \"lib\"
";

const GEO: &str = "module Geo exposing (Point, origin, shifted)

import Geo.Shift exposing (by)

/// A point on the plane.
type alias Point = { x : Float; y : Float }

/// Where it starts.
origin : Point
let origin = { x = 0.0; y = 0.0 }

shifted : Point -> Point
let shifted p = { x = by p.x; y = p.y }
";

const SHIFT: &str = "module Geo.Shift exposing (by)

by : Float -> Float
let by x = x + 1.0
";

const BROKEN: &str = "module Geo exposing (origin)\n\nlet origin = \n";

const HASH: &str = "4f0e0bd5b9b8b1f2a0c9d8e7f6a5b4c3d2e1f0a9b8c7d6e5f4a3b2c1d0e9f8a7";

/// A project using the fetched library `geo`, its package store and a cache
/// directory, all under `name`.
fn fetched(name: &str) -> (PathBuf, PathBuf) {
    let source = "git+https://example.com/geo?tag=v1.0.0&subdir=lib#0123abcd";
    let lock = format!(
        "version = 1\n\n[[package]]\nname = \"geo\"\nversion = \"1.0.0\"\nsource = \"{source}\"\nchecksum = \"sha256:{HASH}\"\n"
    );
    let root = project(
        name,
        &[
            ("app/flick.toml", &APP.replace("DEPENDENCY", FETCHED)),
            ("app/src/App/Main.fl", MAIN),
            ("app/flick.lock", &lock),
            (&format!("store/{HASH}/lib/flick.toml"), LIB),
            (&format!("store/{HASH}/lib/src/Geo.fl"), GEO),
            (&format!("store/{HASH}/lib/src/Geo/Shift.fl"), SHIFT),
        ],
    );
    let geo = root.join(format!("store/{HASH}/lib/src/Geo.fl"));
    (root, geo)
}

/// Declares `std` in the manifest of `geo` under `root`: `deriving Schema`
/// names a module of `std`.
fn declare_std(root: &Path) {
    let manifest = root.join(format!("store/{HASH}/lib/flick.toml"));
    let with_std = format!("{LIB}\n{}", crate::std_without_prelude!());
    fs::write(manifest, with_std).expect("write");
}

/// `flick args` in `root/app` with the store and cache of `root`, or the
/// cache `cache`; the exit code.
fn flick(root: &Path, cache: &str, args: &[&str]) -> Option<i32> {
    flick_with(Path::new(env!("CARGO_BIN_EXE_flick")), root, cache, args)
}

fn flick_with(binary: &Path, root: &Path, cache: &str, args: &[&str]) -> Option<i32> {
    run(binary, root, cache, args).0
}

/// [`flick`], also with its stderr.
fn flick_output(root: &Path, cache: &str, args: &[&str]) -> (Option<i32>, String) {
    run(Path::new(env!("CARGO_BIN_EXE_flick")), root, cache, args)
}

fn run(binary: &Path, root: &Path, cache: &str, args: &[&str]) -> (Option<i32>, String) {
    let out = Command::new(binary)
        .args(args)
        .current_dir(root.join("app"))
        .env("FLICK_STORE", root.join("store"))
        .env("XDG_CACHE_HOME", root.join(cache))
        .env("NO_COLOR", "1")
        .output()
        .expect("flick runs");
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn a_saved_library_is_not_checked_again() {
    let (root, geo) = fetched("package-cache-hit");
    let target = ["check", "--target", "js"];
    assert_eq!(flick(&root, "cache", &["check"]), Some(0));
    for _ in 0..2 {
        assert_eq!(flick(&root, "cache", &target), Some(0));
    }
    // the sources of a fetched library never change in the store: had the
    // runs below read them, these would fail
    fs::write(&geo, BROKEN).expect("write");
    assert_eq!(flick(&root, "other-cache", &["check"]), Some(1));
    assert_eq!(flick(&root, "cache", &["check"]), Some(0));
    // a build compiles the saved module in its file, which must be the text
    // it was checked from: here it says so instead of reading the change, as a
    // check for a target does
    for args in [&target[..], &["build", "--out-dir", "out"]] {
        let (status, stderr) = flick_output(&root, "cache", args);
        assert_eq!(status, Some(1));
        assert!(
            stderr.contains("FLICK-P034") && stderr.contains("changed since"),
            "{stderr}"
        );
    }
}

/// `Geo` with a schema its plugin derives, and `tail` after it.
fn derived(tail: &str) -> String {
    let alias = "type alias Point = { x : Float; y : Float }";
    let head = GEO.replace(alias, &format!("{alias}\n  deriving Schema"));
    assert_ne!(head, GEO);
    format!("{head}{tail}")
}

#[test]
fn a_library_that_derives_is_saved_and_one_with_a_written_block_is_not() {
    // what the compiler's own plugin derives is a function of the sources
    let (root, geo) = fetched("package-cache-derived");
    declare_std(&root);
    fs::write(&geo, derived("")).expect("write");
    let (status, stderr) = flick_output(&root, "cache", &["check"]);
    assert_eq!(status, Some(0), "{stderr}");
    fs::write(&geo, BROKEN).expect("write");
    assert_eq!(flick(&root, "cache", &["check"]), Some(0));

    // a block written out may read what no key of the package holds
    let (root, geo) = fetched("package-cache-block");
    declare_std(&root);
    let block = "\npoints : PureCodec Json Point\nlet points = codec Point.schema {\n  x = field \"x\" Float.json;\n  y = field \"y\" Float.json;\n}\n";
    let import = "import Geo.Shift exposing (by)";
    let written = derived(block).replace(
        import,
        &format!("{import}\nimport Codec\nimport Float\nimport Std.Base exposing (field)"),
    );
    fs::write(&geo, written).expect("write");
    let (status, stderr) = flick_output(&root, "cache", &["check"]);
    assert_eq!(status, Some(0), "{stderr}");
    fs::write(&geo, BROKEN).expect("write");
    assert_eq!(flick(&root, "cache", &["check"]), Some(1));
}

#[test]
fn cached_private_module_stays_private_to_a_dependent() {
    let (root, _) = fetched("package-cache-private");
    let shift = root.join(format!("store/{HASH}/lib/src/Geo/Shift.fl"));
    fs::write(
        &shift,
        SHIFT.replacen("module Geo.Shift", "private module Geo.Shift", 1),
    )
    .expect("private dependency module");
    assert_eq!(flick(&root, "cache", &["check"]), Some(0));

    let main = root.join("app/src/App/Main.fl");
    fs::write(
        &main,
        MAIN.replace(
            "import Geo exposing (origin, shifted)",
            "import Geo exposing (origin, shifted)\nimport Geo.Shift exposing (by)",
        ),
    )
    .expect("import private dependency module");
    for cache in ["cache", "fresh"] {
        let (status, stderr) = flick_output(&root, cache, &["check", "--diagnostics", "json"]);
        assert_eq!(status, Some(1), "{stderr}");
        let diagnostics: Vec<Value> = stderr
            .lines()
            .map(|line| serde_json::from_str(line).expect("JSON diagnostic"))
            .filter(|event: &Value| event["severity"] == "error")
            .collect();
        assert_eq!(diagnostics.len(), 1, "{stderr}");
        assert_eq!(diagnostics[0]["code"], "FLICK-R017");
        assert!(
            Path::new(diagnostics[0]["path"].as_str().expect("source path"))
                .ends_with(Path::new("src").join("App").join("Main.fl")),
            "{stderr}"
        );
        // R017 points at the forbidden module path, not the import keyword
        // or its exposing list.
        let start = MAIN.find("\n\nstart").expect("end of imports") + 1 + "import ".len();
        assert_eq!(
            diagnostics[0]["range"],
            json!({ "start": start, "end": start + "Geo.Shift".len() })
        );
    }
}

#[test]
#[ignore = "needs Node and Go; run `just e2e-tests`"]
fn installed_private_module_public_facade_runs_on_js_and_go() {
    for emit in ["js", "go"] {
        for profile in ["debug", "release"] {
            let (root, geo) = fetched(&format!("package-private-facade-{emit}-{profile}"));
            fs::write(
                root.join(format!("store/{HASH}/lib/src/Geo/Shift.fl")),
                SHIFT.replacen("module Geo.Shift", "private module Geo.Shift", 1),
            )
            .expect("private implementation");
            // Re-export the private implementation, rather than wrapping it.
            fs::write(
                geo,
                "module Geo exposing (by)\nimport Geo.Shift exposing (by)\n",
            )
            .expect("public facade");
            let main = "module App.Main exposing (main)\nimport Geo exposing (by)\nimport Host\nimport Platform\n\
                        main : Unit ->{Host.Console; AppError} Unit\n\
                        let main () = Platform.stdout_line (show (by 41.0))\n";
            let main_path = root.join("app/src/App/Main.fl");
            for (cache, out) in [("cache", "cold"), ("cache", "saved"), ("fresh", "fresh")] {
                // Force a build-artifact miss: the saved run must lower the
                // package interface, not just copy the first executable.
                fs::write(&main_path, format!("{main}\n// {out}\n")).expect("app source");
                let (status, stderr) = flick_output(
                    &root,
                    cache,
                    &[
                        "build",
                        "--target",
                        emit,
                        "--profile",
                        profile,
                        "--out-dir",
                        out,
                    ],
                );
                assert_eq!(status, Some(0), "{emit}/{profile}/{out}: {stderr}");
                let dist = root.join("app").join(out);
                let output = if emit == "js" {
                    Command::new("node")
                        .arg(dist.join(runner_path(false)))
                        .output()
                } else {
                    Command::new(dist.join(executable(MAIN_ENTRY))).output()
                }
                .expect("program runs");
                assert!(
                    output.status.success(),
                    "{emit}/{profile}/{out}: {output:?}"
                );
                assert_eq!(output.stdout, b"42\n", "{emit}/{profile}/{out}");
                assert!(output.stderr.is_empty(), "{output:?}");
            }
        }
    }
}

include!("package_cache/modules.rs");

#[test]
fn a_build_from_saved_modules_is_the_build_from_sources() {
    for (name, geo_text) in [
        ("package-cache-same", GEO.to_owned()),
        // with the code a plugin derived, which a saved module carries too
        ("package-cache-same-derived", derived("")),
    ] {
        same_build(name, &geo_text);
    }
}

fn same_build(name: &str, geo_text: &str) {
    let (root, geo) = fetched(name);
    declare_std(&root);
    fs::write(&geo, geo_text).expect("write");
    let main = root.join("app/src/App/Main.fl");
    assert_eq!(
        flick(&root, "cache", &["build", "--out-dir", "first"]),
        Some(0)
    );
    // a changed module of the project misses the cache of build artifacts
    fs::write(&main, format!("{MAIN}\n// changed\n")).expect("write");
    assert_eq!(
        flick(&root, "cache", &["build", "--out-dir", "saved"]),
        Some(0)
    );
    fs::remove_dir_all(root.join("app/.flick")).expect("artifacts cached");
    assert_eq!(
        flick(&root, "fresh", &["build", "--out-dir", "checked"]),
        Some(0)
    );
    let (saved, checked) = (
        files(&root.join("app/saved")),
        files(&root.join("app/checked")),
    );
    assert!(!saved.is_empty());
    assert_eq!(saved, checked);
}

#[test]
fn a_changed_library_project_or_compiler_checks_again() {
    let (root, geo) = fetched("package-cache-miss");
    assert_eq!(flick(&root, "cache", &["check"]), Some(0));
    fs::write(&geo, BROKEN).expect("write");
    // another binary of the compiler, copied by a process of its own: a
    // child that another test forks while this process writes the copy would
    // hold it open for writing until its `exec`, and running the copy then
    // fails with "Text file busy"
    let copy = root.join("flick-copy");
    #[cfg(unix)]
    assert!(
        Command::new("cp")
            .arg(env!("CARGO_BIN_EXE_flick"))
            .arg(&copy)
            .status()
            .expect("cp runs")
            .success()
    );
    #[cfg(not(unix))]
    fs::copy(env!("CARGO_BIN_EXE_flick"), &copy).expect("copy");
    // APFS can preserve the source timestamp when copying, while the cache
    // fingerprint distinguishes binaries by size and modification time.
    let original = fs::metadata(env!("CARGO_BIN_EXE_flick"))
        .expect("binary metadata")
        .modified()
        .expect("binary modified time");
    let earlier = original
        .checked_sub(Duration::from_secs(1))
        .expect("binary timestamp after epoch");
    fs::File::open(&copy)
        .expect("copied binary")
        .set_times(fs::FileTimes::new().set_modified(earlier))
        .expect("change copied binary timestamp");
    assert_eq!(flick_with(&copy, &root, "cache", &["check"]), Some(1));
    // a setting of the project that checking does not read keeps the library
    let config = root.join("app/flick.toml");
    let app = APP.replace("DEPENDENCY", FETCHED);
    let moved = app.replace("kind = \"app\"", "kind = \"app\"\ntest-dir = \"spec\"");
    fs::write(&config, moved).expect("write");
    assert_eq!(flick(&root, "cache", &["check"]), Some(0));
    // one that it reads does not
    fs::write(&config, format!("{app}\n[lint]\nno-let-assert = false\n")).expect("write");
    assert_eq!(flick(&root, "cache", &["check"]), Some(1));

    // the sources of a path library
    let root = project(
        "package-cache-path",
        &[
            (
                "app/flick.toml",
                &APP.replace("DEPENDENCY", "{ path = \"../lib\" }"),
            ),
            ("app/src/App/Main.fl", MAIN),
            ("lib/flick.toml", LIB),
            ("lib/src/Geo.fl", GEO),
            ("lib/src/Geo/Shift.fl", SHIFT),
        ],
    );
    assert_eq!(flick(&root, "cache", &["check"]), Some(0));
    fs::write(root.join("lib/src/Geo.fl"), BROKEN).expect("write");
    assert_eq!(flick(&root, "cache", &["check"]), Some(1));
}

#[test]
fn the_declarations_of_a_saved_library_keep_its_docs() {
    let (root, geo) = fetched("package-cache-docs");
    assert_eq!(flick(&root, "cache", &["check"]), Some(0));
    // Removing the original source makes the saved interface the only
    // place the declarations can obtain this documentation.
    fs::remove_file(geo).expect("remove checked source");
    let build = ["build", "--declarations", "--out-dir", "out"];
    assert_eq!(flick(&root, "cache", &build), Some(0));
    let dts = fs::read_to_string(root.join("app/out/Geo.d.ts")).expect("declarations");
    assert!(
        dts.contains("/** A point on the plane. */\nexport interface Point {"),
        "{dts}"
    );
    assert!(
        dts.contains("/** Where it starts. */\nexport declare const origin:"),
        "{dts}"
    );
}

/// The files under `dir` with their contents, by relative path.
pub fn files(dir: &Path) -> Vec<(PathBuf, Vec<u8>)> {
    let mut out = Vec::new();
    let mut pending = vec![dir.to_path_buf()];
    while let Some(at) = pending.pop() {
        for entry in fs::read_dir(&at).expect("readable").flatten() {
            let path = entry.path();
            if path.is_dir() {
                if entry.file_name() != "wasmtime" {
                    pending.push(path);
                }
            } else {
                let rel = path.strip_prefix(dir).expect("under dir").to_path_buf();
                out.push((rel, fs::read(&path).expect("readable")));
            }
        }
    }
    out.sort();
    out
}

#[test]
fn worktrees_reuse_verified_package_objects_after_switching_back() {
    let (a, _) = fetched("package-worktree-a");
    let (b, geo) = fetched("package-worktree-b");
    let shared = b.join("cache");
    let cache = shared.to_str().expect("test cache path");
    let build = ["build", "--out-dir", "result"];
    let artifact = |root: &Path| fs::read(root.join("app/result/Geo/Shift.js")).expect("Geo.Shift");
    let run = |root| {
        let (status, stderr) = flick_output(root, cache, &build);
        assert_eq!(status, Some(0), "{stderr}");
    };

    run(&a);
    let initial = artifact(&a);
    let packages = || saved_packages(&shared);
    let first = packages();
    assert_eq!(first.len(), 1, "one checked package");
    let lock = b.join("app/flick.lock");
    let original_lock = fs::read_to_string(&lock).expect("A lock");
    let next_hash = HASH.replace('4', "5");
    let other = b.join("store").join(&next_hash);
    fs::rename(b.join("store").join(HASH), &other).expect("install B revision");
    fs::write(
        other.join("lib/src/Geo/Shift.fl"),
        SHIFT.replace("1.0", "9.0"),
    )
    .expect("B source");
    fs::write(&lock, original_lock.replace(HASH, &next_hash)).expect("B lock");
    run(&b);
    assert_ne!(artifact(&b), initial, "B must use its changed package");
    assert_eq!(packages().len(), 2, "both immutable packages retained");
    assert_eq!(artifact(&a), initial, "B did not overwrite A's output");

    // Return to A through B's checkout. A's workspace, original sources
    // and local outputs are gone; the verified shared object is sufficient.
    fs::remove_dir_all(&a).expect("remove original checkout");
    fs::rename(other, b.join("store").join(HASH)).expect("restore A manifest");
    fs::remove_dir_all(geo.parent().expect("package sources")).expect("offline package");
    fs::write(&lock, original_lock).expect("restore A lock");
    run(&b);
    assert_eq!(artifact(&b), initial, "A's behavior after the return");
    for (_, bytes) in files(&b.join("app/result")) {
        assert!(!String::from_utf8_lossy(&bytes).contains(a.to_str().expect("A checkout path")));
    }
    assert!(packages().contains(&first[0]), "the original objects");
}
