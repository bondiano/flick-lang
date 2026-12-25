//! Roles and plugin rules bound to the official package that provides them:
//! a role counts only from its owner, a package names the version of the
//! roles it declares, and the blocks, derives and runners of an official
//! package apply only in a project that declares it.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;

use crate::builtins_cache::copy_packages;
use crate::common::project;

/// Every implicit package copied under `name`, with `edit` applied to the
/// file `file` of `package`: the directory `FLICK_STD_PATH` names.
fn packages_with(
    name: &str,
    package: &str,
    file: &str,
    edit: impl FnOnce(String) -> String,
) -> PathBuf {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&root);
    let std = copy_packages(&root);
    let path = root.join(package).join(file);
    let text = fs::read_to_string(&path).expect("the file to edit");
    let edited = edit(text.clone());
    assert_ne!(edited, text, "{file} changed");
    fs::write(&path, edited).expect("the edit");
    std
}

/// The JSON diagnostics of `flick check` in `dir`, its `std` at `std`.
fn diagnostics(dir: &Path, std: Option<&Path>) -> (Output, Vec<Value>) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_flick"));
    command
        .args(["check", "--offline", "--diagnostics", "json"])
        .current_dir(dir)
        .env("XDG_CACHE_HOME", dir.join(".cache"));
    if let Some(std) = std {
        command.env("FLICK_STD_PATH", std);
    }
    let out = command.output().expect("flick runs");
    let found = (String::from_utf8_lossy(&out.stderr).lines())
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter(|v| v["type"] == "diagnostic")
        .collect();
    (out, found)
}

fn codes(found: &[Value]) -> Vec<&str> {
    found.iter().filter_map(|d| d["code"].as_str()).collect()
}

/// A project of `name` declaring `dependencies`, its module `App.Main`.
fn app(name: &str, manifest: &str, dependencies: &[&str], main: &str) -> PathBuf {
    let version = flick_core::DEFAULT_STD_VERSION;
    let declared = (dependencies.iter())
        .map(|d| format!("{d} = \"{version}\"\n"))
        .collect::<Vec<_>>()
        .concat();
    let manifest =
        format!("schema-version = 1\n\n[project]\n{manifest}\n[dependencies]\n{declared}");
    project(
        name,
        &[("flick.toml", &manifest), ("src/App/Main.fl", main)],
    )
}

const LIB: &str = "kind = \"lib\"\n";

/// A record whose schema is its codec, through `std`'s `Codec.json`.
const WIRE: &str = "module App.Main exposing (..)

import HttpApi.Derive

type alias User = { name : String }
  deriving Schema

codec : PureCodec Json User
let codec = (HttpApi.Derive.wire_codec : PureCodec Json User)
";

#[test]
fn client_http_does_not_grant_the_server_or_its_derives() {
    for module in ["Http.Router", "Http.Server", "HttpApi", "HttpApi.Derive"] {
        let source = format!("module App.Main exposing (n)\nimport {module}\nn : Int\nlet n = 1\n");
        let dir = app("providers_client_only", LIB, &["http"], &source);
        let (out, found) = diagnostics(&dir, None);
        let message =
            format!("module `{module}` belongs to the package `void-http`, which is not declared");
        assert!(!out.status.success());
        assert!(
            found
                .iter()
                .any(|d| d["code"] == "FLICK-R021" && d["message"] == message),
            "{out:?}"
        );
    }
}

#[test]
fn a_std_without_codec_json_reports_the_use_of_the_schema() {
    let std = packages_with("providers_codec_json", "std", "src/Codec.fl", |text| {
        text.replacen("@lang codec_json\n", "", 1)
    });
    let dir = app(
        "providers_codec_json/app",
        LIB,
        &["std", "stream", "void-http"],
        WIRE,
    );
    let (out, found) = diagnostics(&dir, Some(&std));
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let use_site = (found.iter())
        .find(|d| d["code"] == "FLICK-D011")
        .unwrap_or_else(|| panic!("no D011 in {found:#?}"));
    assert!(
        (use_site["message"].as_str()).is_some_and(|m| m.contains("`Codec.json`")),
        "{use_site:#?}"
    );
    assert!(!String::from_utf8_lossy(&out.stderr).contains("panicked"));
    // the checkout's `std` declares it
    let (out, found) = diagnostics(&dir, None);
    assert_eq!(found, Vec::<Value>::new(), "{out:?}");
}

#[test]
fn a_role_declared_twice_or_by_another_package_does_not_fit() {
    let twice = packages_with("providers_twice", "std", "src/Codec.fl", |text| {
        text + "\n@lang codec_json\nagain : Int\nlet again = 1\n"
    });
    let stray = packages_with(
        "providers_stray",
        "void-http",
        "src/HttpApi/Derive.fl",
        |text| text + "\n@lang queue\ntype Stray = Stray\n",
    );
    let main = "module App.Main exposing (x)\n\nx : Int\nlet x = 1\n";
    for (std, declared, expected) in [
        (
            &twice,
            &["std"][..],
            "`@lang codec_json` is declared twice, in `Codec` and `Codec`",
        ),
        (
            &stray,
            &["std", "void-http"][..],
            "`HttpApi.Derive` of the package `void-http` declares `@lang queue`, a role of the package `std`",
        ),
    ] {
        let dir = app("providers_misplaced", LIB, declared, main);
        let (out, found) = diagnostics(&dir, Some(std));
        assert_eq!(codes(&found), ["FLICK-P043"], "{out:?}");
        assert!(
            (found[0]["message"].as_str()).is_some_and(|m| m.contains(expected)),
            "{found:#?}"
        );
    }
    // a project builds in only the packages of its graph: `void-http` is none of
    // a project that declares `std` alone
    let dir = app("providers_misplaced_elsewhere", LIB, &["std"], main);
    let (out, found) = diagnostics(&dir, Some(&stray));
    assert_eq!(found, Vec::<Value>::new(), "{out:?}");
}

#[test]
fn a_package_of_another_roles_version_is_rejected_before_checking() {
    let std = packages_with("providers_roles", "std", "flick.toml", |text| {
        text.replace("roles = 2", "roles = 1")
    });
    let dir = app(
        "providers_roles/app",
        LIB,
        &["std"],
        "module App.Main exposing (x)\n\nx : Int\nlet x = 1\n",
    );
    let (out, found) = diagnostics(&dir, Some(&std));
    assert_eq!(codes(&found), ["FLICK-P068"], "{out:?}");
    let message = found[0]["message"].as_str().unwrap_or_default();
    assert!(
        message.contains("`std`")
            && message.contains("declares its roles for version 1")
            && message.contains("reads version 2"),
        "{message}"
    );
}

/// `ui { … }` of `ui`, `cli` of `cli` and `server fn` of `void-rpc`, with the
/// derive `Cli.Value`: each needs its package declared.
const HEADS: &str = "module App.Main exposing (..)

import Ui exposing (Ui, plugin ui)

type Mode = Fast | Slow
  deriving Cli.Value

page : Ui
let page = ui {
  heading (text \"count\")
}

let command =
  cli \"plan\" {
    handle fun {} -> ()
  }

ping : Unit ->{Server.Server} Int
server fn ping () = 1
";

#[test]
fn package_blocks_derives_and_runners_need_their_package() {
    let dir = app("providers_heads", LIB, &["std"], HEADS);
    let (out, found) = diagnostics(&dir, None);
    let undeclared: Vec<(&str, &str)> = (found.iter())
        .filter(|d| d["code"] == "FLICK-R021")
        .filter_map(|d| Some((d["message"].as_str()?, d["fixes"][0]["message"].as_str()?)))
        .collect();
    let version = flick_core::DEFAULT_STD_VERSION;
    for (what, package) in [
        ("the derive `Cli.Value`", "cli"),
        ("module `Ui`", "ui"),
        ("the block `cli`", "cli"),
        ("the block `server`", "void-rpc"),
    ] {
        let message = format!("{what} belongs to the package `{package}`, which is not declared");
        let fix = format!("add `{package} = \"{version}\"` to `[dependencies]` of `flick.toml`");
        assert!(
            undeclared.contains(&(message.as_str(), fix.as_str())),
            "{message}: {out:?}\n{found:#?}"
        );
    }
    // declared, they work, and `result { … }` is the language's own
    let declared = app(
        "providers_heads_declared",
        LIB,
        &["std", "stream", "ui", "void-http", "void-rpc", "cli"],
        &format!(
            "{HEADS}\nresult_of : Unit ->{{; AppError}} Result (Errors {{AppError}}) Int\nlet result_of () = result {{ 1 }}\n"
        ),
    );
    let (out, found) = diagnostics(&declared, None);
    assert_eq!(found, Vec::<Value>::new(), "{out:?}");
}

const MAIN: &str = "module App.Main exposing (main)\n\nmain : Unit ->{} Unit\nlet main () = ()\n";

#[test]
fn a_runner_of_an_undeclared_package_is_r021_and_a_declared_one_needs_no_import() {
    let app_manifest =
        |runner: &str| format!("kind = \"app\"\nentry = \"App.Main\"\nrunner = \"{runner}\"\n");
    for (runner, owner) in [
        ("Runner.Cloudflare", "void-http"),
        ("Runner.Browser", "void-browser"),
    ] {
        let dir = app(
            "providers_runner",
            &app_manifest(runner),
            &["std"],
            "module App.Main exposing (main)\n\nmain : Unit ->{; AppError} Unit\nlet main () = ()\n",
        );
        let (out, found) = diagnostics(&dir, None);
        assert_eq!(codes(&found), ["FLICK-R021"], "{out:?}");
        assert_eq!(
            found[0]["message"],
            format!("runner `{runner}` belongs to the package `{owner}`, which is not declared")
        );
    }
    // a runner of a source package the project declares, which no module imports
    let root = project(
        "providers_runner_package",
        &[
            (
                "lib/flick.toml",
                "schema-version = 1\n\n[package]\nname = \"plain\"\nversion = \"0.1.0\"\n\n[project]\nkind = \"lib\"\n",
            ),
            (
                "lib/src/Run/Plain.fl",
                "module Run.Plain exposing (Main, run)\n\ntype alias Main = Unit ->{} Unit\n\nrun : Main ->{} Unit\nlet run main = main ()\n",
            ),
            (
                "app/flick.toml",
                &format!(
                    "schema-version = 1\n\n[project]\n{}\n[dependencies]\nstd = \"{}\"\nplain = {{ path = \"../lib\" }}\n",
                    app_manifest("Run.Plain"),
                    env!("CARGO_PKG_VERSION")
                ),
            ),
            ("app/src/App/Main.fl", MAIN),
        ],
    );
    let (out, found) = diagnostics(&root.join("app"), None);
    assert_eq!(found, Vec::<Value>::new(), "{out:?}");
}

/// A block of a package no trusted source builds in has no code, which says
/// so rather than leaving the block unchecked.
#[test]
fn a_block_of_a_package_built_in_nowhere_has_no_code() {
    let std = packages_with("providers_no_cli", "cli", "src/modules.txt", |_| {
        String::new()
    });
    let cmd = "module App.Main exposing (command)\n\nlet command = cli \"plan\" { handle fun {} -> () }\n";
    let dir = app("providers_no_cli/app", LIB, &["std", "cli"], cmd);
    let (out, found) = diagnostics(&dir, Some(&std));
    assert!(codes(&found).contains(&"FLICK-P036"), "{out:?}");
}
