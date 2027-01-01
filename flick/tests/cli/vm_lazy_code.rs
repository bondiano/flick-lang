//! `flick-vm run --lazy-code`: a program whose code stays in its file, and what
//! happens to it when somebody replaces or changes the file.

use std::fs;
use std::io::{BufRead as _, BufReader, Read as _};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdout, Command, Output, Stdio};

use serde_json::Value;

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

/// The project `name` with a prepared image of `main`.
fn app(name: &str, main: &str) -> PathBuf {
    let dir = project(name, &[("flick.toml", APP), ("src/App/Main.fl", main)]);
    build(&dir);
    dir
}

fn build(dir: &Path) {
    let out = flick_no_path(dir, &["build", "--target", "vm", "--prepared"]);
    assert!(out.status.success(), "{}", stderr(&out));
}

fn vm(dir: &Path, args: &[&str]) -> Output {
    run_clean_env(ensure_flick_vm_bin(), dir, args, &[])
}

#[test]
fn a_program_in_its_file_does_the_same() {
    let dir = app("vm_lazy_same", PLAIN);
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
        assert_eq!(run(&["--lazy-code"]), run(&[]), "{args:?}");
    }
}

#[test]
fn code_that_cannot_stay_in_a_file_is_an_error() {
    let dir = app("vm_lazy_errors", PLAIN);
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
    ] {
        let out = vm(&dir, &[&["run", "--lazy-code"], args].concat());
        let err = stderr(&out);
        assert_eq!(
            (out.status.code(), &*stdout(&out)),
            (Some(code), ""),
            "{err}"
        );
        assert!(err.contains(why), "{err}");
    }
}

/// The code is what a program with many functions takes most of its memory for.
#[test]
fn a_program_runs_in_less_memory_than_its_code_takes() {
    let functions: Vec<String> = (0..400)
        .map(|n| {
            format!(
                "f{n} : Int -> String\n\
                 let f{n} x = \"{n}: \" ++ show (x * {n}) ++ show (x + {n}) ++ show (x - {n})\n\n"
            )
        })
        .collect();
    let choices: Vec<String> = (0..400).map(|n| format!("  | {n} -> f{n} 2\n")).collect();
    let (functions, choices) = (functions.concat(), choices.concat());
    let main = format!(
        "module App.Main exposing (main)\n\nimport Host\nimport Platform\n\n{functions}\
         pick : Int -> String\nlet pick n = match n with\n{choices}  | _ -> \"none\"\n\n\
         main : Unit ->{{Host.Arguments, Host.Console}} Unit\n\
         let main () = Platform.stdout_line (pick (List.length (Platform.args ())))\n"
    );
    let dir = app("vm_lazy_memory", &main);
    let peak = |options: &[&str]| {
        let args = [&["run"], options, &["dist/main.fvb", "--", "a", "b"]].concat();
        let log = [("FLICK_MEMORY", "run.json")];
        let out = run_clean_env(ensure_flick_vm_bin(), &dir, &args, &log);
        assert_eq!(stdout(&out), "2: 440\n", "{}", stderr(&out));
        let log = fs::read(dir.join("run.json")).expect("the log");
        let log: Value = serde_json::from_slice(&log).expect("JSON");
        log["allocator"].as_u64().expect("the peak")
    };
    let (lazy, whole) = (peak(&["--lazy-code"]), peak(&["--native", "off"]));
    assert!(2 * lazy < whole, "{lazy} of {whole} bytes");
}

/// A run of `WAITS` that has begun and has not called `late`.
fn started(dir: &Path) -> (Child, BufReader<ChildStdout>) {
    let mut child = Command::new(ensure_flick_vm_bin())
        .args(["run", "--lazy-code", "dist/main.fvb"])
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
/// Windows does not remove a file that is open.
#[cfg(unix)]
#[test]
fn a_new_build_leaves_a_running_program_alone() {
    let dir = app("vm_lazy_replaced", WAITS);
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

#[test]
fn a_file_that_changes_in_place_ends_its_program() {
    let dir = app("vm_lazy_changed", WAITS);
    let file = dir.join("dist/main.fvb");
    let whole = fs::read(&file).expect("the image");
    let flipped: Vec<u8> = whole.iter().map(|byte| byte ^ 1).collect();
    for bytes in [&flipped[..], &whole[..100]] {
        let run = started(&dir);
        fs::write(&file, bytes).expect("write");
        let (is_ok, out, err) = finished(&dir, run);
        assert_eq!((is_ok, &*out), (false, ""), "{err}");
        assert!(err.contains("the file of the program changed"), "{err}");
        fs::write(&file, &whole).expect("write");
    }
}
