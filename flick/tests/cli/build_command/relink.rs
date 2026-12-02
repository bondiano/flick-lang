use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use flick_core::build::runner_file;

use super::{APP, flick_in, project};

const MAIN: &str = r#"module App.Main exposing (main)

import App.Lib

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
            assert!(log.contains("backend generate #1: guest call"), "{log}");
        }
        let js = caller(&dir);
        assert_eq!(!js.contains("get"), embedded, "{js}");
        assert_eq!(execute(&dir), format!("[\"{value}\"]\n"));
        assert!(!build(&dir).contains("backend generate #1: guest call"));

        let clean = app("inlined_body_clean", get);
        build(&clean);
        assert_eq!(caller(&clean), js);
        assert_eq!(execute(&clean), execute(&dir));
    }
}
