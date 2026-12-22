//! Entries of the caches in the package store whose bytes changed but still
//! decode, that were cut short or that stand under another key: each is
//! rejected by its checksum, and the command gives what it gives without them.

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, SystemTime};

use flick_backend::{Backend as _, BackendId};

use crate::common::{APP, project, seal};

const MAIN: &str = "module App.Main exposing (main)

import Host
import Platform
import Shape

main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line Shape.name
";

const MISMATCH: &str = "its checksum does not match";

/// The files under `dir`, each path with its bytes.
fn files(dir: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    let mut found = BTreeMap::new();
    for entry in fs::read_dir(dir).into_iter().flatten() {
        let path = entry.expect("an entry").path();
        if path.is_dir() {
            found.append(&mut files(&path));
        } else {
            let bytes = fs::read(&path).expect("a file");
            found.insert(path, bytes);
        }
    }
    found
}

/// An app over an npm package that ships Flick sources, both old enough for
/// the store to remember what their files hash to.
fn app(name: &str) -> PathBuf {
    let dir = project(
        name,
        &[
            ("flick.toml", APP),
            ("src/App/Main.fl", MAIN),
            ("package.json", r#"{"dependencies":{"shape":"1.0.0"}}"#),
            (
                "node_modules/shape/package.json",
                r#"{"name":"shape","version":"1.0.0","flick":{"source-dir":"src"}}"#,
            ),
            (
                "node_modules/shape/src/Shape.fl",
                "module Shape exposing (name)\n\nname : String\nlet name = \"square\"\n",
            ),
        ],
    );
    let old = SystemTime::now() - Duration::from_mins(1);
    for path in files(&dir.join("node_modules")).into_keys() {
        (File::options().write(true).open(&path))
            .and_then(|file| file.set_modified(old))
            .expect("an old file");
    }
    dir
}

/// Builds `dir` past its build cache: what it wrote, or `None` if it
/// failed, and its log.
fn build(dir: &Path, store: &Path, target: &str) -> (Option<BTreeMap<PathBuf, Vec<u8>>>, String) {
    let _ = fs::remove_dir_all(dir.join(".flick"));
    let _ = fs::remove_dir_all(dir.join("dist"));
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["build", "--offline", "--quiet", "--timings"])
        .args(["--target", target])
        .current_dir(dir)
        .env("FLICK_STORE", store)
        .env("NO_COLOR", "1")
        .output()
        .expect("flick runs");
    let log = String::from_utf8(out.stderr).expect("utf-8 stderr");
    let built = out.status.success().then(|| files(&dir.join("dist")));
    (built, log)
}

/// `bytes` with the first `from` replaced by `to`, which is as long.
fn changed(bytes: &[u8], from: &[u8], to: &[u8]) -> Option<Vec<u8>> {
    assert_eq!(from.len(), to.len());
    let at = bytes.windows(from.len()).position(|w| w == from)?;
    let mut damaged = bytes.to_vec();
    damaged[at..at + to.len()].copy_from_slice(to);
    Some(damaged)
}

/// A stamp with another first digit of the digest it remembers.
fn another_digest(stamp: &[u8]) -> Option<Vec<u8>> {
    let at = stamp.iter().position(|byte| *byte == b'\n')? + 1;
    let mut damaged = stamp.to_vec();
    damaged[at] = if stamp[at] == b'0' { b'1' } else { b'0' };
    Some(damaged)
}

/// A cache: the kind of its records, which paths of the store are its
/// entries, and an entry changed so that it still decodes.
type Cache = (&'static str, fn(&str) -> bool, fn(&[u8]) -> Option<Vec<u8>>);

const CACHES: [Cache; 4] = [
    (
        "backend-descriptor-cbor-v1",
        |path| path.starts_with("descriptors/"),
        |bytes| changed(bytes, b"storage.local", b"storage.lOcal"),
    ),
    (
        "backend-package-files-json-v1",
        |path| path.ends_with(".files.json"),
        |bytes| changed(bytes, b"[\"package.json\"", b"[\"package.jsom\""),
    ),
    (
        "backend-packages-cbor-v1",
        |path| path.contains("/packages/"),
        |bytes| changed(bytes, b"shape/src", b"shape/srd"),
    ),
    (
        "stamp-v1",
        |path| path.starts_with("stamps/"),
        another_digest,
    ),
];

#[test]
fn a_damaged_entry_of_the_store_is_made_again() {
    let dir = app("damaged_store_entries");
    let store = dir.join("store");
    let relative = |path: &Path| {
        let path = path.strip_prefix(&store).expect("in the store");
        path.to_string_lossy().replace('\\', "/")
    };
    let (clean, log) = build(&dir, &store, "js");
    let clean = clean.unwrap_or_else(|| panic!("{log}"));
    let whole = files(&store);
    // another project and another backend leave entries under other keys
    let other = app("damaged_store_other");
    assert!(build(&other, &store, "js").0.is_some());
    build(&other, &store, "wasm");
    let mut others = files(&store);
    others.retain(|path, _| !whole.contains_key(path));

    for (kind, holds, change) in CACHES {
        let entries: Vec<_> = (whole.iter())
            .filter(|(path, _)| holds(&relative(path)))
            .collect();
        let (_, misfiled) = (others.iter())
            .find(|(path, _)| holds(&relative(path)))
            .unwrap_or_else(|| panic!("another {kind}"));
        for what in ["changed", "cut short", "misfiled"] {
            let mut damaged = Vec::new();
            for (path, bytes) in &entries {
                let bad = match what {
                    "changed" => change(bytes),
                    "cut short" => Some(bytes[..bytes.len() - 1].to_vec()),
                    _ => Some(misfiled.clone()),
                };
                if let Some(bad) = bad {
                    fs::write(path, bad).expect("a damaged entry");
                    damaged.push(path);
                }
            }
            assert!(!damaged.is_empty(), "{kind} {what}");
            let (built, log) = build(&dir, &store, "js");
            assert_eq!(built.as_ref(), Some(&clean), "{kind} {what}: {log}");
            for path in damaged {
                let name = path.file_name().expect("a name").to_string_lossy();
                let rejected = format!("Rejected as damaged: {kind} {name}: {MISMATCH}");
                assert!(log.contains(&rejected), "{what}: {rejected}\n{log}");
                assert_eq!(
                    fs::read(path).expect("an entry"),
                    whole[*path],
                    "{kind} {what}: saved anew"
                );
            }
        }
    }
    assert!(!build(&dir, &store, "js").1.contains("Rejected"));
}

/// A flag the selected backend does not know is looked up in every descriptor
/// of the store, where the name of a file is all that says what it describes.
/// The command ends there, before it has timings to report.
#[test]
fn a_damaged_descriptor_names_no_backend() {
    let dir = project("damaged_descriptor_scan", &[("flick.toml", APP)]);
    let store = dir.join("store");
    let entry = store.join("descriptors/aaaa.cbor");
    fs::create_dir_all(entry.parent().expect("a parent")).expect("descriptors");
    let log = || {
        let out = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(["build", "--frobnicate"])
            .current_dir(&dir)
            .env("FLICK_STORE", &store)
            .env("NO_COLOR", "1")
            .output()
            .expect("flick runs");
        assert!(!out.status.success(), "{out:?}");
        String::from_utf8(out.stderr).expect("utf-8 stderr")
    };
    let declares = "declares `--frobnicate`";
    assert!(!log().contains(declares));

    let mut descriptor = flick_backend_js::Javascript.describe();
    descriptor.identity = BackendId {
        id: "test/literal".into(),
        version: "1.0.0".into(),
    };
    descriptor.options[0].parameter.name = "frobnicate".into();
    let mut bytes = Vec::new();
    ciborium::into_writer(&descriptor, &mut bytes).expect("encode");
    let record = |name: &str| seal("backend-descriptor-cbor-v1", name, bytes.clone());
    let whole = record("aaaa");
    fs::write(&entry, &whole).expect("a descriptor");
    let known = log();
    assert!(known.contains("`test/literal` declares"), "{known}");

    for (what, damaged) in [
        (
            "changed",
            changed(&whole, b"test/literal", b"test/misread").expect("its id"),
        ),
        ("cut short", whole[..whole.len() - 1].to_vec()),
        ("misfiled", record("bbbb")),
    ] {
        fs::write(&entry, damaged).expect("a damaged descriptor");
        let log = log();
        assert!(!log.contains(declares), "{what}: {log}");
    }
}
