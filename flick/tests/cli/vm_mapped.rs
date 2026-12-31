//! `flick-vm run --mapped`: a program whose code stays in its file, and what
//! happens to it when somebody replaces or changes the file.

use std::fs;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};
use std::process::Output;
#[cfg(unix)]
use std::{
    io::{BufRead as _, BufReader, Read as _},
    process::{Child, ChildStdout, Command, Stdio},
};

use crate::common::{APP, project};
use crate::vm::{flick_no_path, stderr, stdout};
use crate::vm_exe::{ensure_flick_vm_bin, run_clean_env};

const PLAIN: &str = r#"module App.Main exposing (main)

import App
import Host
import Platform

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () = match Platform.args () with
  | [] -> Platform.stdout_line "nothing to do"
  | [first, ..._] -> App.fail first
"#;

/// Calls `late` for the first time once the file `go` is there.
#[cfg(unix)]
const WAITS: &str = r#"module App.Main exposing (main)

import Duration
import Effect
import File
import Host
import Platform

late : Int -> String
let late n = "version " ++ show (n * 1)

wait : Unit ->{Async, File.FileSystem} Unit
let wait () =
  try ignore (File.read_text "go") with
  | File.ReadError _ ->
    Effect.sleep (Result.with_default Duration.zero (Duration.millis 5))
    wait ()

main : Unit ->{Async, Host.Console} Unit
let main () = provide File.node {
  Platform.stdout_line "started"
  wait ()
  Platform.stdout_line (late 1)
}
"#;

/// The project `name` with a read-only prepared image of `main`.
fn app(name: &str, main: &str) -> PathBuf {
    let dir = project(name, &[("flick.toml", APP), ("src/App/Main.fl", main)]);
    build(&dir);
    dir
}

fn build(dir: &Path) {
    let out = flick_no_path(dir, &["build", "--target", "vm", "--prepared"]);
    assert!(out.status.success(), "{}", stderr(&out));
    set_readonly(&dir.join("dist/main.fvb"));
}

fn set_readonly(file: &Path) {
    let mut rights = fs::metadata(file).expect("metadata").permissions();
    rights.set_readonly(true);
    fs::set_permissions(file, rights).expect("read-only");
}

fn vm(dir: &Path, args: &[&str]) -> Output {
    run_clean_env(ensure_flick_vm_bin(), dir, args, &[])
}

#[test]
fn a_mapped_program_does_the_same() {
    let dir = app("vm_mapped_same", PLAIN);
    for args in [
        &["dist/main.fvb"][..],
        &["dist/main.fvb", "--", "late"],
        &["--deny", "clock", "dist/main.fvb"],
        &["--stats-json", "-", "--native", "off", "dist/main.fvb"],
    ] {
        let run = |options: &[&str]| {
            let out = vm(&dir, &[&["run"], options, args].concat());
            (out.status.code(), stdout(&out), stderr(&out))
        };
        assert_eq!(run(&["--mapped"]), run(&[]), "{args:?}");
    }
}

#[test]
fn a_mapping_that_cannot_be_is_an_error() {
    let dir = app("vm_mapped_errors", PLAIN);
    set_readonly(&dir.join("dist/main.fvm"));
    for (args, code, why) in [
        (
            &["--native", "on", "dist/main.fvb"][..],
            2,
            "needs all code in memory",
        ),
        (
            &["dist/main.fvm"],
            1,
            "does not start as a prepared image does",
        ),
        (&["dist/none.fvb"], 1, "dist/none.fvb"),
        #[cfg(unix)]
        (&["src/App/Main.fl"], 1, "has to be read-only"),
    ] {
        let out = vm(&dir, &[&["run", "--mapped"], args].concat());
        let err = stderr(&out);
        assert_eq!(
            (out.status.code(), &*stdout(&out)),
            (Some(code), ""),
            "{err}"
        );
        assert!(err.contains(why), "{err}");
    }
}

/// A mapped run of `WAITS` that has begun and has not called `late`.
#[cfg(unix)]
fn started(dir: &Path) -> (Child, BufReader<ChildStdout>) {
    let mut child = Command::new(ensure_flick_vm_bin())
        .args(["run", "--mapped", "dist/main.fvb"])
        .current_dir(dir)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn");
    let mut out = BufReader::new(child.stdout.take().expect("stdout"));
    let mut line = String::new();
    out.read_line(&mut line).expect("a line");
    assert_eq!(line, "started\n");
    (child, out)
}

/// Lets it go on: its success and what else it says.
#[cfg(unix)]
fn finished(
    dir: &Path,
    (child, mut out): (Child, BufReader<ChildStdout>),
) -> (bool, String, String) {
    fs::write(dir.join("go"), "").expect("go");
    let mut rest = String::new();
    out.read_to_string(&mut rest).expect("the output");
    let ended = child.wait_with_output().expect("the end");
    fs::remove_file(dir.join("go")).expect("remove");
    (ended.status.success(), rest, stderr(&ended))
}

/// A build renames its files into place, so what runs keeps the file it has.
#[cfg(unix)]
#[test]
fn a_new_build_leaves_a_mapped_program_alone() {
    let dir = app("vm_mapped_replaced", WAITS);
    let old = started(&dir);
    let next = WAITS.replace("late 1", "late 2");
    fs::write(dir.join("src/App/Main.fl"), next).expect("write");
    build(&dir);
    let new = started(&dir);
    fs::remove_dir_all(dir.join("dist")).expect("remove");
    let says = |version: &str| (true, format!("version {version}\n"), String::new());
    assert_eq!(finished(&dir, old), says("1"));
    assert_eq!(finished(&dir, new), says("2"));
}

#[cfg(unix)]
#[test]
fn a_file_that_changes_in_place_ends_its_program() {
    let dir = app("vm_mapped_changed", WAITS);
    let file = dir.join("dist/main.fvb");
    let whole = fs::read(&file).expect("the image");
    let flipped: Vec<u8> = whole.iter().map(|byte| byte ^ 1).collect();
    for bytes in [&flipped[..], &whole[..100]] {
        let run = started(&dir);
        fs::set_permissions(&file, fs::Permissions::from_mode(0o644)).expect("writable");
        fs::write(&file, bytes).expect("write");
        let (is_ok, out, err) = finished(&dir, run);
        assert_eq!((is_ok, &*out), (false, ""), "{err}");
        assert!(err.contains("the file of the program changed"), "{err}");
        fs::write(&file, &whole).expect("write");
        set_readonly(&file);
    }
}
