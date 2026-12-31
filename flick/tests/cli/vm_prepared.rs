//! `flick build --target vm --prepared`: the second image of a program, which
//! `flick-vm` starts without preparing it.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

use crate::common::{APP, project};
use crate::vm::{flick_no_path, stderr, stdout};
use crate::vm_exe::{ensure_flick_vm_bin, run_clean_env};

/// Reads a clock, prints, closes a scope with a finalizer and leaves with an error
/// when it has an argument.
const MAIN: &str = r#"module App.Main exposing (main)

import App
import Clock
import Host
import Platform

work : List String ->{Host.Console; AppError} Unit
let work args =
  scope {
    Scope.add_finalizer (task { Platform.stdout_line "closed" })
    Platform.stdout_line "open"
    match args with
    | [] -> ()
    | [first, ..._] -> App.fail first
  }

main : Unit ->{Host.Arguments, Host.Clock, Host.Console; AppError} Unit
let main () = if Clock.current_time_millis () > 0 then work (Platform.args ())
"#;

const LIBRARY: &str =
    "module App.Tool exposing (double)\n\ndouble : Int -> Int\nlet double x = x + x\n";

const CALLS_C: &str = r#"module App.Main exposing (main)

import Host
import Platform

nope : Int -> Int
foreign pure nope from "./no_such_library" "nope"

main : Unit ->{Host.Console} Unit
let main () = Platform.stdout_line (show (nope 1))
"#;

fn app(name: &str, main: &str) -> PathBuf {
    let tool = ("src/App/Tool.fl", LIBRARY);
    project(
        name,
        &[("flick.toml", APP), ("src/App/Main.fl", main), tool],
    )
}

fn build(dir: &Path, args: &[&str]) -> Output {
    flick_no_path(dir, &[&["build", "--target", "vm"], args].concat())
}

fn vm(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = run_clean_env(ensure_flick_vm_bin(), dir, args, &[]);
    (out.status.code(), stdout(&out), stderr(&out))
}

#[test]
fn the_vm_runs_the_second_image_as_the_first() {
    let dir = app("vm_prepared_runs", MAIN);
    let (ordinary, prepared) = (dir.join("dist/main.fvm"), dir.join("dist/main.fvb"));
    let out = build(&dir, &[]);
    assert!(out.status.success(), "{}", stderr(&out));
    let bytes = fs::read(&ordinary).expect("the image");
    assert!(!prepared.exists(), "nobody asked for it");

    let out = build(&dir, &["--prepared"]);
    assert!(out.status.success(), "{}", stderr(&out));
    assert_eq!(fs::read(&ordinary).expect("the image"), bytes);
    let first = fs::read(&prepared).expect("the prepared image");
    assert!(first.len() < bytes.len());
    let out = build(&dir, &["--prepared", "--out-dir", "again"]);
    assert!(out.status.success(), "{}", stderr(&out));
    let again = fs::read(dir.join("again/main.fvb")).expect("the prepared image");
    assert_eq!(again, first);

    for (options, args, expected, says) in [
        (&[][..], &[][..], "open\nclosed\n", ""),
        (
            &["--native", "on"],
            &["--", "late"],
            "open\nclosed\n",
            "late",
        ),
        (&["--deny", "clock"], &[], "", "capability"),
    ] {
        let run = |image: &str| vm(&dir, &[&["run"], options, &[image], args].concat());
        let answer = run("dist/main.fvb");
        let (code, out, err) = &answer;
        assert_eq!(
            (*code == Some(0), &**out),
            (says.is_empty(), expected),
            "{err}"
        );
        assert!(err.contains(says), "{err}");
        assert_eq!(answer, run("dist/main.fvm"), "{options:?} {args:?}");
    }
}

#[test]
fn what_a_prepared_image_cannot_do_is_an_error() {
    let dir = app("vm_prepared_errors", MAIN);
    let out = build(&dir, &["--prepared"]);
    assert!(out.status.success(), "{}", stderr(&out));
    for (args, why) in [
        (
            &["run", "--vm-tier", "reference", "dist/main.fvb"][..],
            "holds the code of the Engine",
        ),
        (
            &["run", "--entry", "App.Main.work", "dist/main.fvb"],
            "was prepared for the `main` of `App.Main`",
        ),
    ] {
        let (code, out, err) = vm(&dir, args);
        assert_eq!((code, &*out), (Some(1), ""), "{err}");
        assert!(err.contains(why), "{err}");
    }
    let out = flick_no_path(&dir, &["run", "--target", "vm", "dist/main.fvb"]);
    assert!(!out.status.success());
    assert!(stderr(&out).contains("prepared"), "{}", stderr(&out));

    let calls_c = app("vm_prepared_calls_c", CALLS_C);
    for (dir, module, why) in [
        (
            &dir,
            &["src/App/Tool.fl"][..],
            "which the program does not have",
        ),
        (&calls_c, &[], "cannot call C functions"),
    ] {
        let into = |options: &[&str]| build(dir, &[options, module].concat());
        let ordinary = into(&["--out-dir", "other"]);
        assert!(ordinary.status.success(), "{}", stderr(&ordinary));
        let out = into(&["--prepared", "--out-dir", "none"]);
        assert!(!out.status.success(), "{module:?}");
        assert!(stderr(&out).contains(why), "{}", stderr(&out));
        assert!(!dir.join("none").exists(), "{module:?}");
    }
}
