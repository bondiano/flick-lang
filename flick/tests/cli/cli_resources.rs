//! `flick run --resources`: the app prints and exits as it does without
//! the flag, and its stderr is followed by the report of its regions. The
//! program and report of `tests/run/runtime/resource_report` are reused.
//! Ignored by default: part of `just e2e`.

use crate::common;

use std::env;
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use common::{APP, project};

/// Fails after adding a finalizer: exit code 1 and a defect on stderr.
const DYING: &str = "module App.Main exposing (main)

import Effect
import Host

main : Unit ->{IO, Host.Console; AppError} Unit
let main () = scope {
  Scope.add_finalizer (task { Host.raw_stdout_line \"released\" })
  Effect.die \"stopped\"
}
";

const DYING_REPORT: &str = "resources:
main 1
  scope 1.1
    opened #1 add_finalizer src/App/Main.fl:8
    closed #1
exit fail
";

fn run(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(args)
        .current_dir(dir)
        .output()
        .expect("flick runs")
}

/// The file of the runtime case `resource_report` with extension `ext`.
fn fixture(ext: &str) -> String {
    let case = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/run/runtime/resource_report");
    fs::read_to_string(case.with_extension(ext)).expect("the case")
}

/// Runs `main` on `target` without and with `--resources`: the same
/// stdout and exit code, and the report after the stderr of the plain run.
fn same_with_the_report(name: &str, target: &str, main: &str, report: &str) {
    let dir = project(name, &[("flick.toml", APP), ("src/App/Main.fl", main)]);
    let plain = run(&dir, &["run", "--quiet", "--target", target]);
    let reported = run(&dir, &["run", "--quiet", "--target", target, "--resources"]);
    assert_eq!(reported.stdout, plain.stdout, "{target}: stdout");
    assert_eq!(
        reported.status.code(),
        plain.status.code(),
        "{target}: exit"
    );
    let stderr = |out: &Output| String::from_utf8_lossy(&out.stderr).into_owned();
    assert_eq!(
        stderr(&reported),
        stderr(&plain) + report,
        "{target}: stderr"
    );
}

fn check(target: &str) {
    let report =
        fixture("resources").replace("tests/run/runtime/resource_report.fl", "src/App/Main.fl");
    let name = format!("resources_{target}");
    same_with_the_report(&name, target, &fixture("fl"), &report);
    let name = format!("resources_dying_{target}");
    same_with_the_report(&name, target, DYING, DYING_REPORT);
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn the_report_leaves_a_js_run_as_it_is() {
    check("js");
}

#[test]
#[ignore = "needs Go"]
fn the_report_leaves_a_go_run_as_it_is() {
    check("go");
}

#[test]
fn the_vm_target_refuses_the_report() {
    let dir = project(
        "resources_vm",
        &[("flick.toml", APP), ("src/App/Main.fl", DYING)],
    );
    let out = run(&dir, &["run", "--target", "vm", "--resources"]);
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("`--resources` needs the js or go target")
    );
}

#[test]
#[ignore = "needs Go"]
fn a_go_run_names_its_own_sources_and_ships_no_path_of_the_build() {
    // Go's build cache answers the second project from the first
    for name in ["go_paths_first", "go_paths_second"] {
        let dir = project(name, &[("flick.toml", APP), ("src/App/Main.fl", DYING)]);
        let out = run(&dir, &["run", "--quiet", "--target", "go", "--resources"]);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.ends_with(DYING_REPORT), "{name}: {stderr}");
        let built = run(&dir, &["build", "--target", "go"]);
        assert!(built.status.success(), "{name}: {built:?}");
        let exe = dir.join(format!("dist/flick-main{}", env::consts::EXE_SUFFIX));
        let exe = fs::read(exe).expect("the executable");
        let path = b"/go_paths_";
        assert!(
            !exe.windows(path.len()).any(|bytes| bytes == path),
            "{name}: the executable has the path of the project"
        );
    }
}
