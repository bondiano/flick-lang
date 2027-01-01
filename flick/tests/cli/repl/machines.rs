//! A `machine` block in a session: the names of its code are known only after
//! the plugin has expanded it.

use std::process::{Command, Stdio};

use super::{stderr, stdout};
use crate::common::{APP, project};

const LAMP: &str = "machine Lamp {
  initial Off
  state Off | On
  event Press
  on Off + Press -> On
  on On + Press -> Off
  otherwise reject
}";

const SHOWN: &str = "match step initial Press with
  | Machine.Accepted _ _ -> \"accepted\"
  | Machine.Rejected _ -> \"rejected\"";

#[test]
fn a_machine_entered_again_takes_the_place_of_the_first() {
    entered_again("vm");
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn a_machine_entered_again_in_node_takes_the_place_of_the_first() {
    entered_again("js");
}

fn entered_again(target: &str) {
    let version = env!("CARGO_PKG_VERSION");
    let packages = "[dependencies]\n";
    let manifest = APP.replace(packages, &format!("{packages}machine = \"{version}\"\n"));
    let main = "module App.Main exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n";
    let dir = project(
        &format!("repl_machine_again_{target}"),
        &[("flick.toml", &*manifest), ("src/App/Main.fl", main)],
    );
    let stuck = LAMP.replace("  on Off + Press -> On\n", "");
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["--offline", "repl", "--target", target, "--eval"])
        .args(["import Machine exposing (plugin machine)", "--eval", LAMP])
        .args(["--eval", SHOWN, "--eval", &stuck, "--eval", SHOWN])
        .current_dir(&dir)
        .env("NO_COLOR", "1")
        .stdin(Stdio::null())
        .output()
        .expect("run the REPL");
    let shown = stdout(&out);
    assert!(out.status.success(), "{target}: {shown}\n{}", stderr(&out));
    let answers: Vec<_> = (shown.lines()).filter(|l| l.contains("ted\"")).collect();
    assert_eq!(
        answers,
        ["\"accepted\" : String", "\"rejected\" : String"],
        "{target}: {shown}"
    );
}
