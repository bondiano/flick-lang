//! The official packages in a directory the user can edit: `std` that
//! `FLICK_STD_PATH` names, and one of the others as a path dependency.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use flick_core::project::config::official_source;

use super::{APP, BROKEN, GEO, HASH, LIB, MAIN, SHIFT, declare_std, fetched, flick_output};
use crate::common::{GRAPHS, module_cache_files, project};
use crate::module_store::reasons_in;
use crate::vm_exe::copy_dir_filtered;

const TOTAL: &str = "module Geo exposing (Point, origin, shifted)

import Monoids exposing (Sum(..))

type alias Point = { x : Float; y : Float }

origin : Point
let origin = { x = 0.0; y = 0.0 }

shifted : Point -> Point
let shifted p =
  let Sum x = Sum p.x
  { x = x; y = p.y }
";

fn packages() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages")
}

/// The release of the official package `name` as `flick.lock` pins it.
fn pinned(name: &str) -> String {
    let version = env!("CARGO_PKG_VERSION");
    let source = official_source(name, version).key();
    format!(
        "\n[[package]]\nname = \"{name}\"\nversion = \"{version}\"\nsource = \"{source}#0123abcd\"\nchecksum = \"sha256:{HASH}\"\n"
    )
}

/// The lock may still pin the release that the directory stands for.
#[test]
fn an_edit_of_an_overriding_std_is_seen_wherever_it_lies() {
    for (name, mine) in [
        ("package-cache-std-inside", "store/mine"),
        ("package-cache-std-outside", "mine"),
    ] {
        let (root, geo) = fetched(name);
        declare_std(&root);
        fs::write(geo, TOTAL).expect("write");
        let lock = root.join("app/flick.lock");
        let locked = fs::read_to_string(&lock).expect("the lock") + &pinned("std");
        fs::write(lock, locked).expect("write");
        let mine = root.join(mine);
        copy_dir_filtered(&packages(), &mine);
        let check = || {
            let out = Command::new(env!("CARGO_BIN_EXE_flick"))
                .args(["check", "--offline"])
                .current_dir(root.join("app"))
                .env("FLICK_STORE", root.join("store"))
                .env("FLICK_STD_PATH", mine.join("std"))
                .env("XDG_CACHE_HOME", root.join("cache"))
                .env("NO_COLOR", "1")
                .output()
                .expect("flick runs");
            let said = String::from_utf8_lossy(&out.stderr).into_owned();
            (out.status.code(), said)
        };
        let (code, said) = check();
        assert_eq!(code, Some(0), "{name}: {said}");
        let monoids = mine.join("std/src/Monoids.fl");
        let mut text = fs::read_to_string(&monoids).expect("a module of `std`");
        for (old, new) in [
            ("type Sum = Sum Float", "type Sum = Total Float"),
            (
                "combine (Sum a) (Sum b) = Sum (a + b)",
                "combine (Total a) (Total b) = Total (a + b)",
            ),
            ("empty = Sum 0", "empty = Total 0"),
        ] {
            assert!(text.contains(old), "{old}");
            text = text.replace(old, new);
        }
        fs::write(&monoids, text).expect("write");
        let (code, said) = check();
        assert_eq!(code, Some(1), "{name}: `Sum` is no constructor now: {said}");
        assert!(
            said.contains("Geo.fl") && !said.contains("Monoids.fl"),
            "{said}"
        );
    }
}

/// As a path dependency, and as a release that the lock pins and a directory
/// beside `FLICK_STD_PATH` stands for.
#[test]
fn an_official_package_in_a_directory_is_checked_by_modules() {
    let version = env!("CARGO_PKG_VERSION");
    for (name, dependency) in [
        (
            "package-cache-machine-path",
            "{ path = \"../mine/machine\" }",
        ),
        ("package-cache-machine-locked", &format!("\"{version}\"")),
    ] {
        let app = APP.replace("geo = DEPENDENCY", &format!("machine = {dependency}"));
        let lock = format!("version = 1\n{}", pinned("machine"));
        let root = project(
            name,
            &[
                ("app/flick.toml", &app),
                ("app/flick.lock", &lock),
                ("app/src/App/Main.fl", MAIN),
                ("mine/machine/flick.toml", &LIB.replace("geo", "machine")),
                ("mine/machine/src/Geo.fl", GEO),
                ("mine/machine/src/Geo/Shift.fl", SHIFT),
            ],
        );
        let std = root.join("mine/std");
        copy_dir_filtered(&packages().join("std"), &std);
        let checked = || {
            let mut all = reasons_in(&root, "app", Some(&std));
            all.retain(|module| !module.ends_with(": taken from the store"));
            all
        };
        assert_eq!(checked().len(), 3, "{name}: the first check");
        let shift = root.join("mine/machine/src/Geo/Shift.fl");
        fs::write(shift, SHIFT.replace("1.0", "2.0")).expect("write");
        assert_eq!(checked(), ["Geo.Shift: source"], "{name}: a body");
        let graphs = |part| module_cache_files(&root.join("cache"), part).len();
        assert_eq!((graphs(GRAPHS), graphs("package-graphs")), (2, 1), "{name}");
    }
}

/// A package that only an example of the documentation uses is saved, though
/// the example is not.
#[test]
fn a_library_that_an_example_uses_is_not_checked_again() {
    let (root, geo) = fetched("package-cache-example");
    let main = "module App.Main exposing (main)

import Host
import Platform

/// ```flick
/// module App.Demo exposing (main)
///
/// import Geo exposing (origin)
///
/// main : Unit -> Unit
/// let main () =
///   let _ = origin
///   ()
/// ```
main : Unit ->{Host.Console; AppError} Unit
let main () = Platform.stdout_line \"main\"
";
    fs::write(root.join("app/src/App/Main.fl"), main).expect("write");
    let doc = ["doc", "--out-dir", "api", "--check-examples"];
    let (code, said) = flick_output(&root, "cache", &doc);
    assert_eq!(code, Some(0), "{said}");
    // what runs is the saved package, which knows the text it was checked from
    fs::write(geo, BROKEN).expect("write");
    let (code, said) = flick_output(&root, "cache", &doc);
    assert_eq!(code, Some(1), "{said}");
    assert!(
        said.contains("FLICK-P034") && said.contains("changed since"),
        "{said}"
    );
}
