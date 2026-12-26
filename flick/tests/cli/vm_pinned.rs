//! `flick build --target vm --store` pins each entry's program, and
//! `flick run --target vm --store --program` restores one from the store
//! alone: after its sources change and go, an old root still prints what it
//! printed when it was built.
#![cfg(feature = "vm")]

use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

use crate::common::project;
use crate::vm::{VM_TIERS, flick_no_path, stderr, stdout};

#[path = "vm_pinned/code.rs"]
mod code;
#[path = "vm_pinned/gc.rs"]
mod gc;
#[path = "vm_pinned/remote.rs"]
mod remote;
#[path = "vm_pinned/repl.rs"]
mod repl;
#[path = "vm_pinned/server.rs"]
mod server;

const MANIFEST: &str = concat!(
    "schema-version = 1\n\n[project]\nkind = \"app\"\nentry = \"Main\"\n\n",
    "[package]\nname = \"greeter\"\nversion = \"0.1.0\"\n\n",
    "[dependencies]\nstd = \"",
    env!("CARGO_PKG_VERSION"),
    "\"\n",
);

const MAIN: &str = "module Main exposing (main)

import Host
import Platform
import Greet

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line Greet.greeting
";

fn greet(text: &str) -> String {
    format!("module Greet exposing (greeting)\n\ngreeting : String\nlet greeting = \"{text}\"\n")
}

/// Builds the project in `dir` into the store `store` and returns the root
/// of its `main`.
fn pin(dir: &Path, store: &Path) -> String {
    let store = store.to_str().expect("a UTF-8 path");
    let out = flick_no_path(dir, &["build", "--target", "vm", "--store", store]);
    assert!(out.status.success(), "{}", stderr(&out));
    let printed = stdout(&out);
    let root = printed.strip_prefix("main ").expect("`main <root>`").trim();
    assert_eq!(root.len(), 72, "{printed}");
    root.to_owned()
}

fn run(dir: &Path, store: &Path, root: &str, tier: &[&str]) -> (Option<i32>, String, String) {
    let store = store.to_str().expect("a UTF-8 path");
    let mut args = vec!["run", "--target", "vm", "--store", store, "--program", root];
    args.extend(tier);
    let out = flick_no_path(dir, &args);
    (out.status.code(), stdout(&out), stderr(&out))
}

/// The start of the names of interface, artifact and manifest objects:
/// protocol, algorithm, domain and schema.
const INTERFACE: &str = "01010301";
const ARTIFACT: &str = "01010e01";
const MANIFEST_OBJECT: &str = "01010f01";

/// The interface objects in `store`, sorted.
fn interfaces(store: &Path) -> Vec<PathBuf> {
    objects(store, INTERFACE)
}

/// The objects in `store` whose names start with `prefix`, sorted.
fn objects(store: &Path, prefix: &str) -> Vec<PathBuf> {
    let mut objects: Vec<_> = fs::read_dir(store.join("cas/v1/objects"))
        .expect("a store")
        .flat_map(|shard| fs::read_dir(shard.expect("a shard").path()).expect("objects"))
        .map(|object| object.expect("an object").path())
        .filter(|path| {
            path.file_name()
                .is_some_and(|name| name.to_string_lossy().starts_with(prefix))
        })
        .collect();
    objects.sort();
    objects
}

#[test]
fn an_old_pinned_program_runs_from_its_store_after_its_sources_go() {
    let dir = project(
        "vm_pinned_program",
        &[
            ("flick.toml", MANIFEST),
            ("src/Main.fl", MAIN),
            ("src/Greet.fl", &greet("hello v1")),
        ],
    );
    let store = dir.with_file_name("vm_pinned_program_store");
    let _ = fs::remove_dir_all(&store);
    let first = pin(&dir, &store);
    assert_eq!(pin(&dir, &store), first, "a rebuild pins the same root");
    fs::write(dir.join("README.md"), "notes\n").expect("an irrelevant edit");
    assert_eq!(
        pin(&dir, &store),
        first,
        "an irrelevant edit keeps the root"
    );
    // repoint the live `greeting`
    fs::write(dir.join("src/Greet.fl"), greet("hello v2")).expect("an edit");
    let second = pin(&dir, &store);
    assert_ne!(second, first);

    let elsewhere = dir.with_file_name("vm_pinned_program_cwd");
    fs::remove_dir_all(&dir).expect("the sources removed");
    let _ = fs::remove_dir_all(&elsewhere);
    fs::create_dir_all(&elsewhere).expect("a working directory");
    for tier in VM_TIERS {
        let ran = run(&elsewhere, &store, &first, tier);
        assert_eq!(
            ran,
            (Some(0), "hello v1\n".into(), String::new()),
            "{tier:?}"
        );
        let ran = run(&elsewhere, &store, &second, tier);
        assert_eq!(
            ran,
            (Some(0), "hello v2\n".into(), String::new()),
            "{tier:?}"
        );
    }
}

#[test]
fn a_store_missing_part_of_a_closure_runs_nothing() {
    let dir = project(
        "vm_pinned_missing",
        &[
            ("flick.toml", MANIFEST),
            ("src/Main.fl", MAIN),
            ("src/Greet.fl", &greet("hello")),
        ],
    );
    let store = dir.with_file_name("vm_pinned_missing_store");
    let _ = fs::remove_dir_all(&store);
    let root = pin(&dir, &store);
    // an interface, which only module manifests reach: removing one breaks
    // the program's closure, not the image's action record
    let interfaces = interfaces(&store);
    let first = run(&dir, &store, &root, &[]);
    assert_eq!(first, (Some(0), "hello\n".into(), String::new()));
    fs::remove_file(&interfaces[0]).expect("an interface removed");
    let broken = run(&dir, &store, &root, &[]);
    assert_eq!(broken.0, Some(1), "{}", broken.2);
    assert_eq!(broken.1, "", "nothing runs");
    let name = interfaces[0]
        .file_name()
        .expect("a name")
        .to_string_lossy()
        .into_owned();
    assert!(broken.2.contains("FLICK-P012"), "{}", broken.2);
    assert!(
        broken
            .2
            .contains(&format!("names {name}, which the store lacks")),
        "{}",
        broken.2
    );
    assert_eq!(
        run(&dir, &store, &root, &[]),
        broken,
        "the same error each run"
    );

    // a root no build published: same length, last digit changed
    let wrong = format!(
        "{}{}",
        &root[..71],
        if root.ends_with('0') { '1' } else { '0' }
    );
    let unknown = run(&dir, &store, &wrong, &[]);
    assert_eq!(unknown.0, Some(1), "{}", unknown.2);
    assert!(unknown.2.contains("which the store lacks"), "{}", unknown.2);
}

/// A build killed before it recorded the image, an object torn by a power
/// loss and a staging file a killed build left long ago: the program misses,
/// and the next build repairs the store and removes the staging file.
#[test]
fn the_next_build_repairs_what_interrupted_ones_left() {
    let dir = project(
        "vm_pinned_debris",
        &[
            ("flick.toml", MANIFEST),
            ("src/Main.fl", MAIN),
            ("src/Greet.fl", &greet("hello")),
        ],
    );
    let store = dir.with_file_name("vm_pinned_debris_store");
    let _ = fs::remove_dir_all(&store);
    let root = pin(&dir, &store);
    fs::remove_dir_all(store.join("actions")).expect("the records removed");
    let torn = &interfaces(&store)[0];
    let whole = fs::read(torn).expect("an interface");
    fs::write(torn, &whole[..whole.len() / 2]).expect("a torn interface");
    let orphan = torn.with_file_name(".staging-1-0");
    fs::write(&orphan, b"part").expect("a staging file");
    let long_ago = SystemTime::now() - Duration::from_hours(2);
    (File::options().write(true).open(&orphan))
        .and_then(|file| file.set_modified(long_ago))
        .expect("an old staging file");

    let missed = run(&dir, &store, &root, &[]);
    assert_eq!((missed.0, missed.1.as_str()), (Some(1), ""), "{}", missed.2);
    assert!(missed.2.contains("FLICK-P012"), "{}", missed.2);
    assert_eq!(pin(&dir, &store), root, "the same root");
    assert!(!orphan.exists(), "the build swept the staging file");
    assert_eq!(fs::read(torn).expect("an interface"), whole);
    assert_eq!(
        run(&dir, &store, &root, &[]),
        (Some(0), "hello\n".into(), String::new())
    );
}

/// A flipped byte, a truncated object and the bytes of another object in
/// place of an interface or of the image: the program misses, the bad bytes
/// are set aside, and the next build restores what a run without the store
/// prints.
#[test]
fn a_damaged_object_misses_until_the_next_build_restores_the_clean_run() {
    let dir = project(
        "vm_pinned_damaged",
        &[
            ("flick.toml", MANIFEST),
            ("src/Main.fl", MAIN),
            ("src/Greet.fl", &greet("hello")),
        ],
    );
    let store = dir.with_file_name("vm_pinned_damaged_store");
    let _ = fs::remove_dir_all(&store);
    let root = pin(&dir, &store);
    let clean = flick_no_path(&dir, &["run", "--target", "vm"]);
    let clean = (clean.status.code(), stdout(&clean), stderr(&clean));
    assert_eq!(clean, (Some(0), "hello\n".into(), String::new()));
    let other = fs::read(&objects(&store, MANIFEST_OBJECT)[0]).expect("a manifest");
    // the image is by far the largest artifact of the program
    let image = (objects(&store, ARTIFACT).into_iter())
        .max_by_key(|path| fs::metadata(path).map_or(0, |meta| meta.len()))
        .expect("an image");
    for target in [&interfaces(&store)[0], &image] {
        let whole = fs::read(target).expect("an object");
        let mut flipped = whole.clone();
        *flipped.last_mut().expect("a byte") ^= 1;
        let truncated = whole[..whole.len() / 2].to_vec();
        for damaged in [flipped, truncated, other.clone()] {
            fs::write(target, &damaged).expect("a damaged object");
            let missed = run(&dir, &store, &root, &["--timings"]);
            assert_eq!((missed.0, missed.1.as_str()), (Some(1), ""), "{}", missed.2);
            for said in [
                "FLICK-P012",
                "the store is corrupt",
                "build it again with `--store`",
                "Rejected as damaged: store object ",
            ] {
                assert!(missed.2.contains(said), "{said}: {}", missed.2);
            }
            assert!(!target.exists(), "set aside");
            let held = fs::read_dir(store.join("cas/v1/quarantine")).expect("a quarantine");
            let held: Vec<_> = held.map(|e| fs::read(e.expect("held").path())).collect();
            assert!(held.iter().flatten().any(|bytes| *bytes == damaged));
            let again = run(&dir, &store, &root, &[]);
            assert_eq!((again.0, again.1.as_str()), (Some(1), ""), "{}", again.2);
            assert_eq!(pin(&dir, &store), root, "the same root");
            assert_eq!(fs::read(target).expect("an object"), whole);
            assert_eq!(run(&dir, &store, &root, &[]), clean);
        }
    }
}

#[test]
fn a_pinned_program_with_constrained_values_and_instances_runs_from_its_store() {
    let lib = "\
module Lib exposing (Box(..), same, label)

type Box a = Box a

instance Eq a => Eq (Box a) =
  let eq (Box x) (Box y) = x == y

same : Eq a => a -> a -> Bool
let same x y = x == y

label : Eq a => a -> Box a -> String
let label x b = if same (Box x) b then \"same\" else \"diff\"
";
    let main = "\
module Main exposing (main)

import Host
import Platform
import Lib exposing (Box(..))

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line (Lib.label 1 (Box 1) ++ \",\" ++ Lib.label 1 (Box 2))
";
    let dir = project(
        "vm_pinned_constrained",
        &[
            ("flick.toml", MANIFEST),
            ("src/Main.fl", main),
            ("src/Lib.fl", lib),
        ],
    );
    let store = dir.with_file_name("vm_pinned_constrained_store");
    let _ = fs::remove_dir_all(&store);
    let root = pin(&dir, &store);
    let clean = flick_no_path(&dir, &["run", "--target", "vm"]);
    assert!(clean.status.success(), "{}", stderr(&clean));
    let expected = stdout(&clean);
    assert_eq!(expected, "same,diff\n");
    for tier in VM_TIERS {
        let pinned = run(&dir, &store, &root, tier);
        assert_eq!(
            pinned,
            (Some(0), expected.clone(), String::new()),
            "tier {tier:?}"
        );
    }
}
