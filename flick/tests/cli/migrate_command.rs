//! `flick migrate numbered-placeholders`: legacy `_1` names become ordinary
//! names; modern placeholders, exposed names and ambiguous owners stay.

use std::path::{Path, PathBuf};
use std::{fs, path};

use crate::common::flick_in;

const MANIFEST: &str = "schema-version = 1\n\n[project]\nkind = \"app\"\nentry = \"App.Main\"\nsource-dir = \"src\"\n\n[build]\ntarget = \"js\"\n";

fn project(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src/App")).expect("tmp dir");
    fs::write(dir.join("flick.toml"), MANIFEST).expect("manifest");
    for (path, text) in files {
        fs::write(dir.join(path), text).expect("source");
    }
    dir
}

fn read(dir: &Path, path: &str) -> String {
    fs::read_to_string(dir.join(path)).expect("read")
}

const MAIN: &str = "module App.Main exposing (main)

import App.Util exposing (twice)

main : Unit -> Unit
let main () =
  let _1 = twice 2
  if _1 + 1 > 3 then () else ()
";

const UTIL: &str = "module App.Util exposing (twice, swap)

type alias Pair = { _1 : Int; second : Int }

swap : (_1, b) -> (b, _1)
let swap (x, y) = (y, x)

_3 : Int -> Pair
let _3 _2 = { _1 = _2; second = 0 }

twice : Int -> Int
let twice n =
  let _2 = _3 n
  _2._1 * 2
";

#[test]
fn private_legacy_names_are_renamed_across_files() {
    let dir = project(
        "migrate_private",
        &[("src/App/Main.fl", MAIN), ("src/App/Util.fl", UTIL)],
    );
    let preview = flick_in(&dir, &["migrate", "numbered-placeholders"]);
    assert_eq!(preview.status.code(), Some(0), "{preview:?}");
    let stdout = String::from_utf8_lossy(&preview.stdout);
    assert!(
        stdout.contains("src/App/Util.fl\n  3:21 rename `_1` to `legacy_1`"),
        "{stdout}"
    );
    assert!(stdout.contains("14 occurrences to rename"), "{stdout}");
    assert_eq!(
        read(&dir, "src/App/Util.fl"),
        UTIL,
        "a preview writes nothing"
    );

    let write = flick_in(&dir, &["migrate", "numbered-placeholders", "--write"]);
    assert_eq!(write.status.code(), Some(0), "{write:?}");
    assert_eq!(
        read(&dir, "src/App/Main.fl"),
        MAIN.replace("_1", "legacy_1")
    );
    assert_eq!(
        read(&dir, "src/App/Util.fl"),
        UTIL.replace("_1", "legacy_1")
            .replace("_2", "legacy_2")
            .replace("_3", "legacy_3")
    );
    let check = flick_in(&dir, &["check"]);
    assert_eq!(check.status.code(), Some(0), "{check:?}");

    let again = flick_in(&dir, &["migrate", "numbered-placeholders", "--write"]);
    assert_eq!(
        String::from_utf8_lossy(&again.stdout),
        "no names spelled `_1`, `_2`, … to migrate\n"
    );
}

#[test]
fn exposed_names_and_mixed_owners_are_reported_not_written() {
    let public = "module App.Public exposing (_9)\n\n_9 : Int\nlet _9 = 9\n";
    let mixed =
        "module App.Mixed exposing (f)\n\nlet _1 = 10\n\nf : Int -> Int\nlet f = (_1 + _2)\n";
    let main = "module App.Main exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n";
    let dir = project(
        "migrate_reported",
        &[
            ("src/App/Public.fl", public),
            ("src/App/Mixed.fl", mixed),
            ("src/App/Main.fl", main),
        ],
    );
    let out = flick_in(
        &dir,
        &["migrate", "numbered-placeholders", "--write", "--json"],
    );
    assert_eq!(out.status.code(), Some(1), "what is left is reported");
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("json");
    let decisions = |file: &str| -> Vec<String> {
        report["files"]
            .as_array()
            .expect("files")
            .iter()
            .find(|f| f["path"].as_str().is_some_and(|p| p.ends_with(file)))
            .expect("file")["spots"]
            .as_array()
            .expect("spots")
            .iter()
            .map(|s| s["decision"].as_str().expect("decision").to_owned())
            .collect()
    };
    assert_eq!(decisions("Public.fl"), ["public"; 3]);
    assert_eq!(decisions("Mixed.fl"), ["rename", "ambiguous", "ambiguous"]);
    assert_eq!(report["written"], serde_json::json!([]));
    assert_eq!(report["attention"].as_array().expect("attention").len(), 2);
    assert_eq!(read(&dir, "src/App/Public.fl"), public);
    assert_eq!(read(&dir, "src/App/Mixed.fl"), mixed);
}
