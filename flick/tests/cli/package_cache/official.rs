//! The official packages in a directory the user can edit: `std` that
//! `FLICK_STD_PATH` names, and one of the others as a path dependency.

use std::fs;
use std::path::Path;
use std::process::Command;

use flick_core::project::config::official_source;

use super::{APP, GEO, HASH, LIB, MAIN, SHIFT, declare_std, fetched};
use crate::common::project;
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

/// The lock may still pin the release that the directory stands for.
#[test]
fn an_edit_of_an_overriding_std_is_seen_wherever_it_lies() {
    let version = env!("CARGO_PKG_VERSION");
    let source = official_source("std", version).key();
    let pinned = format!(
        "\n[[package]]\nname = \"std\"\nversion = \"{version}\"\nsource = \"{source}#0123abcd\"\nchecksum = \"sha256:{HASH}\"\n"
    );
    let ours = Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages");
    for (name, packages) in [
        ("package-cache-std-inside", "store/mine"),
        ("package-cache-std-outside", "mine"),
    ] {
        let (root, geo) = fetched(name);
        declare_std(&root);
        fs::write(geo, TOTAL).expect("write");
        let lock = root.join("app/flick.lock");
        let locked = fs::read_to_string(&lock).expect("the lock") + &pinned;
        fs::write(lock, locked).expect("write");
        let packages = root.join(packages);
        copy_dir_filtered(&ours, &packages);
        let check = || {
            let out = Command::new(env!("CARGO_BIN_EXE_flick"))
                .args(["check", "--offline"])
                .current_dir(root.join("app"))
                .env("FLICK_STORE", root.join("store"))
                .env("FLICK_STD_PATH", packages.join("std"))
                .env("XDG_CACHE_HOME", root.join("cache"))
                .env("NO_COLOR", "1")
                .output()
                .expect("flick runs");
            let said = String::from_utf8_lossy(&out.stderr).into_owned();
            (out.status.code(), said)
        };
        let (code, said) = check();
        assert_eq!(code, Some(0), "{name}: {said}");
        let monoids = packages.join("std/src/Monoids.fl");
        let text = fs::read_to_string(&monoids).expect("a module of `std`");
        let renamed = text.replace("type Sum = Sum Float", "type Sum = Total Float");
        fs::write(&monoids, renamed.replace("Sum a", "Total a")).expect("write");
        let (code, said) = check();
        assert_eq!(code, Some(1), "{name}: `Sum` is no constructor now: {said}");
    }
}

#[test]
fn an_official_package_in_a_directory_is_checked_by_modules() {
    let app = APP.replace("geo = DEPENDENCY", "machine = { path = \"../lib\" }");
    let root = project(
        "package-cache-official",
        &[
            ("app/flick.toml", &app),
            ("app/src/App/Main.fl", MAIN),
            ("lib/flick.toml", &LIB.replace("geo", "machine")),
            ("lib/src/Geo.fl", GEO),
            ("lib/src/Geo/Shift.fl", SHIFT),
        ],
    );
    let checked = || {
        let mut all = reasons_in(&root, "app", None);
        all.retain(|module| !module.ends_with(": taken from the store"));
        all
    };
    assert_eq!(checked().len(), 3, "the first check");
    let shift = root.join("lib/src/Geo/Shift.fl");
    fs::write(shift, SHIFT.replace("1.0", "2.0")).expect("write");
    assert_eq!(checked(), ["Geo.Shift: source"], "a body");
}
