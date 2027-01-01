use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, UNIX_EPOCH};

use flick_core::build::runner_file;

use super::{APP, flick_in, project};

/// The phase of a build that is not taken from its cache.
const GENERATED: &str = " ms  backend units: generate\n";

const MAIN: &str = r#"module App.Main exposing (main)

import App.Lib
import Host
import Platform

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let users = List.map ({ name = _1; nick = _1 ++ "!" }) (Platform.args ())
  Platform.stdout_line (show (List.map App.Lib.get users))
"#;

fn library(get: &str) -> String {
    format!(
        "module App.Lib exposing (User, get)\n\ntype alias User = {{ name : String; nick : String }}\n\nget : User -> String\nlet get {get}\n"
    )
}

fn app(name: &str, get: &str) -> PathBuf {
    project(
        name,
        &[
            ("flick.toml", APP),
            ("src/App/Lib.fl", &library(get)),
            ("src/App/Main.fl", MAIN),
        ],
    )
}

fn build(dir: &Path) -> String {
    let output = flick_in(dir, &["build", "--profile", "release", "--timings"]);
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stderr).expect("timings")
}

fn execute(dir: &Path) -> String {
    let output = Command::new("node")
        .arg(Path::new("dist").join(runner_file("main", false)))
        .arg("Ada")
        .current_dir(dir)
        .output()
        .expect("node");
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stdout).expect("runner output")
}

fn caller(dir: &Path) -> String {
    fs::read_to_string(dir.join("dist/App/Main.js")).expect("emitted caller")
}

#[test]
#[ignore = "needs Node and pnpm install"]
fn an_inlined_projection_tracks_the_body_and_changes_to_eligibility() {
    let dir = app("inlined_body_changes", "= .name");
    for (i, (get, value, embedded)) in [
        ("= .name", "Ada", true),
        ("= .nick", "Ada!", true),
        ("user = user.name ++ user.nick", "AdaAda!", false),
        ("= .name", "Ada", true),
    ]
    .into_iter()
    .enumerate()
    {
        fs::write(dir.join("src/App/Lib.fl"), library(get)).expect("edit body");
        let log = build(&dir);
        if i < 3 {
            assert!(log.contains(GENERATED), "{log}");
        }
        let js = caller(&dir);
        assert_eq!(!js.contains("get"), embedded, "{js}");
        assert_eq!(execute(&dir), format!("[\"{value}\"]\n"));
        assert!(!build(&dir).contains(GENERATED));

        let clean = app("inlined_body_clean", get);
        build(&clean);
        assert_eq!(caller(&clean), js);
        assert_eq!(execute(&clean), execute(&dir));
    }
}

#[test]
#[ignore = "needs Node and pnpm install"]
fn a_symbolic_caller_rebinds_without_replacing_its_artifact() {
    let dir = app("symbolic_js_caller", "user = user.name ++ \"1\"");
    build(&dir);
    let bytes = caller(&dir);
    assert!(bytes.contains("get"), "{bytes}");
    assert_eq!(execute(&dir), "[\"Ada1\"]\n");
    let path = dir.join("dist/App/Main.js");
    File::options()
        .write(true)
        .open(&path)
        .expect("published caller")
        .set_modified(UNIX_EPOCH + Duration::from_secs(10_000))
        .expect("set modification time");
    let modified = || {
        fs::metadata(&path)
            .and_then(|meta| meta.modified())
            .expect("caller modification time")
    };
    let stamp = modified();

    let body = "user = user.name ++ \"2\"";
    let edited = library(body);
    fs::write(dir.join("src/App/Lib.fl"), &edited).expect("change the callee");
    assert!(build(&dir).contains(GENERATED));
    assert_eq!(caller(&dir), bytes);
    assert_eq!(modified(), stamp);
    assert_eq!(execute(&dir), "[\"Ada2\"]\n");
    let clean = app("symbolic_js_caller_clean", body);
    build(&clean);
    assert_eq!(caller(&clean), bytes);
    assert_eq!(execute(&clean), execute(&dir));

    let incompatible = edited
        .replace("User -> String", "String -> String")
        .replace("user.name ++", "user ++");
    fs::write(dir.join("src/App/Lib.fl"), incompatible).expect("change the signature");
    let rejected = flick_in(&dir, &["build", "--profile", "release"]);
    assert!(!rejected.status.success());
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains("FLICK-T"),
        "{rejected:?}"
    );
    assert_eq!(modified(), stamp);
    assert_eq!(execute(&dir), "[\"Ada2\"]\n");
}
