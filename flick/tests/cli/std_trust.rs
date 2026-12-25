//! Which sources of `std` the compiler trusts to declare what it relies on.
//! The checkout the compiler is built from is trusted, and its `std` is built
//! in; a copy of it elsewhere is not, and loads as an ordinary package whose
//! `@lang` roles and `flick:` bindings are `FLICK-R016`. Without
//! `FLICK_STD_PATH`, which trusts what it names.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

use crate::common::project;

const MAIN: &str = "module App.Main exposing (size)

import Bytes

size : Int
let size = Bytes.length Bytes.empty
";

fn checkout_std() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../packages/std")
}

/// A copy of this checkout's `std` at `to`.
pub fn copy_std(to: &Path) {
    fn copy(from: &Path, to: &Path) {
        fs::create_dir_all(to).expect("dir");
        for entry in fs::read_dir(from).expect("dir").flatten() {
            let (path, target) = (entry.path(), to.join(entry.file_name()));
            if path.is_dir() {
                copy(&path, &target);
            } else {
                fs::copy(&path, &target).expect("copy");
            }
        }
    }
    copy(&checkout_std(), to);
}

fn manifest(std: &Path) -> String {
    format!(
        "schema-version = 1\n\n[project]\nkind = \"lib\"\n\n[dependencies]\nstd = {{ path = \"{}\" }}\n",
        std.display().to_string().replace('\\', "/")
    )
}

/// The diagnostics of `flick check` in `dir` without `FLICK_STD_PATH`.
fn check(dir: &Path) -> Vec<Value> {
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["check", "--offline", "--diagnostics", "json"])
        .current_dir(dir)
        .env("FLICK_STD_PATH", "")
        .output()
        .expect("flick runs");
    (String::from_utf8_lossy(&out.stderr).lines())
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter(|v| v["type"] == "diagnostic")
        .collect()
}

#[test]
fn a_copy_of_std_is_untrusted_and_loads_as_a_package() {
    let root = project("std-trust-copy", &[("app/src/App/Main.fl", MAIN)]);
    let copy = root.join("std");
    copy_std(&copy);
    fs::write(root.join("app/flick.toml"), manifest(&copy)).expect("the manifest");
    let found = check(&root.join("app"));
    let roles: Vec<&Value> = found.iter().filter(|d| d["code"] == "FLICK-R016").collect();
    // the copy's own module, not a built-in one
    let in_copy = |d: &Value| {
        d["path"]
            .as_str()
            .is_some_and(|p| p.replace('\\', "/").ends_with("std/src/Bytes.fl"))
    };
    let starts = |d: &Value, text: &str| d["message"].as_str().is_some_and(|m| m.starts_with(text));
    assert!(
        roles.iter().any(|d| in_copy(d) && starts(d, "`@lang`")),
        "{found:#?}"
    );
    assert!(
        roles
            .iter()
            .any(|d| in_copy(d) && starts(d, "a `flick:` binding")),
        "{found:#?}"
    );
    assert!(
        (roles.iter()).all(|d| d["message"]
            .as_str()
            .is_some_and(|m| m.contains("source the compiler does not trust"))),
        "{roles:#?}"
    );
}

#[test]
fn the_checkout_std_is_trusted_and_built_in() {
    let dir = project("std-trust-checkout", &[("src/App/Main.fl", MAIN)]);
    fs::write(dir.join("flick.toml"), manifest(&checkout_std())).expect("the manifest");
    let found = check(&dir);
    assert!(found.is_empty(), "{found:#?}");
}

/// Framework packages can use the server API, but the roles and host
/// bindings stay with the trusted http and rpc providers.
#[test]
fn a_framework_dependency_cannot_register_server_roles_or_runtime_bindings() {
    let dir = project(
        "server-trust",
        &[
            (
                "app/flick.toml",
                r#"schema-version = 1
[project]
kind = "lib"
[dependencies]
third-party = { path = "../third-party" }
"#,
            ),
            (
                "app/src/Consumer.fl",
                "module Consumer exposing (answer)\nimport Boundary\nanswer : String\nlet answer = Boundary.value\n",
            ),
            (
                "third-party/flick.toml",
                r#"schema-version = 1
[package]
name = "third-party"
version = "0.1.0"
flick = ">=0.5, <0.6"
[project]
kind = "lib"
"#,
            ),
            (
                "third-party/src/Boundary.fl",
                r#"module Boundary exposing (..)

@lang server
service Server

@lang server_function
type Function (r : ServiceRow)

@lang server_guarded
type Guarded (r : ServiceRow)

@lang wire_codec
value : String
foreign pure value from "flick:server/Functions" "value"
"#,
            ),
        ],
    );
    let found = check(&dir.join("app"));
    assert_eq!(found.len(), 5, "{found:#?}");
    for diagnostic in &found {
        assert_eq!(diagnostic["code"], "FLICK-R016", "{diagnostic}");
        assert!(
            diagnostic["path"]
                .as_str()
                .is_some_and(|p| Path::new(p).ends_with("third-party/src/Boundary.fl")),
            "{diagnostic}"
        );
    }
}
