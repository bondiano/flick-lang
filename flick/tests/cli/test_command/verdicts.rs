//! `flick test` shows the run that passed instead of making the same run
//! again: `runs.txt`, which the tests write and no declaration names,
//! counts the runs that were made.

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};
use std::{env, fs, thread};

use super::project;

const COUNTED: &str = r#"module Test.Sample exposing (tests)

import Effect
import File
import Platform
import Test
import App.Lib as Lib

/// Adds a mark to `runs.txt`.
count : Unit ->{Async, File.FileSystem} Unit
let count () =
  let runs =
    try File.read_text "runs.txt" with
    | File.ReadError _ -> ""
    | File.OpenError _ -> ""
  try File.write_text "runs.txt" (runs ++ "x") with
  | File.WriteError _ -> ()

fixture : Unit ->{Async, File.FileSystem} String
let fixture () =
  try File.read_text "fixtures/greeting.txt" with
  | File.ReadError message -> message
  | File.OpenError message -> message

tests : List Test.Test
let tests =
  [
    Test.effect_test
      "greets"
      (task {
        provide File.node { count () }
        let text = provide File.node { fixture () }
        Platform.stderr_line "read ${text}"
        Test.check (Test.equal true (String.starts_with "hello" text))
        Test.check (Test.equal None (Platform.env "UNDECLARED"))
        Test.check (Test.equal 1 Lib.one)
        WAIT
      })
  ]
"#;

const DECLARED: &str = "\n[test]\ninputs = [\"fixtures\"]\nenv = [\"GREETING\"]\n";

/// A project whose test reads a file and the environment, with `[test]` as
/// `declared` says; `wait` is the last line of the test.
fn counted(name: &str, declared: &str, wait: &str) -> PathBuf {
    let dir = project(name);
    let config = fs::read_to_string(dir.join("flick.toml")).expect("config");
    fs::write(dir.join("flick.toml"), config + declared).expect("config");
    fs::write(
        dir.join("test/Test/Sample.fl"),
        COUNTED
            .replace("${text}", "\\{text}")
            .replace(
                "import Effect\n",
                if wait == "()" { "" } else { "import Effect\n" },
            )
            .replace("WAIT", wait),
    )
    .expect("suite");
    fs::create_dir(dir.join("fixtures")).expect("dir");
    fs::write(dir.join("fixtures/greeting.txt"), "hello").expect("fixture");
    dir
}

fn command(dir: &Path, args: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_flick"));
    command.arg("test").args(args).current_dir(dir);
    command.env_remove("GREETING").env_remove("UNDECLARED");
    command
}

fn run(dir: &Path, args: &[&str]) -> Output {
    command(dir, args).output().expect("flick runs")
}

fn runs(dir: &Path) -> usize {
    fs::read(dir.join("runs.txt")).map_or(0, |marks| marks.len())
}

fn reused(out: &Output) -> bool {
    String::from_utf8_lossy(&out.stderr).contains("Reusing test verdict")
}

/// What the tests wrote to stderr, without the phases of the build.
fn said(out: &Output) -> bool {
    String::from_utf8_lossy(&out.stderr).contains("read hello")
}

#[test]
#[ignore = "needs Node and pnpm install"]
fn a_run_that_passed_stands_until_something_it_reads_changes() {
    for target in ["js", "go"] {
        let dir = counted(&format!("verdict-{target}"), DECLARED, "()");
        let args = ["--target", target];
        let first = run(&dir, &args);
        assert!(first.status.success(), "{target}: {first:?}");
        assert!(!reused(&first) && said(&first), "{target}: {first:?}");
        assert_eq!(runs(&dir), 1, "{target}");

        let again = run(&dir, &args);
        assert!(again.status.success(), "{target}: {again:?}");
        assert!(reused(&again) && said(&again), "{target}: {again:?}");
        assert_eq!(again.stdout, first.stdout, "{target}");
        assert_eq!(runs(&dir), 1, "{target}");

        // an edit that leaves the build as it was
        let lib = dir.join("src/App/Lib.fl");
        let source = fs::read_to_string(&lib).expect("source");
        fs::write(&lib, format!("{source}\n// a note\n")).expect("source");
        assert!(reused(&run(&dir, &args)), "{target}");
        let undeclared = command(&dir, &args)
            .env("UNDECLARED", "1")
            .output()
            .expect("flick runs");
        assert!(reused(&undeclared), "{target}: {undeclared:?}");
        assert_eq!(runs(&dir), 1, "{target}");

        let mut expected = 1;
        let mut made = |what: &str, out: &Output| {
            expected += 1;
            assert!(out.status.success(), "{target}, {what}: {out:?}");
            assert_eq!(runs(&dir), expected, "{target}, {what}: {out:?}");
        };
        fs::write(dir.join("fixtures/greeting.txt"), "hello!").expect("fixture");
        made("a byte of a fixture", &run(&dir, &args));
        fs::write(dir.join("fixtures/another.txt"), "").expect("fixture");
        made("a new fixture", &run(&dir, &args));
        for value in ["", "hi"] {
            let out = command(&dir, &args).env("GREETING", value).output();
            made("a declared variable", &out.expect("flick runs"));
        }
        made("a seed", &run(&dir, &["--target", target, "--seed", "7"]));
        made(
            "--no-cache",
            &run(&dir, &["--target", target, "--no-cache"]),
        );
        fs::write(&lib, source.replace("= 1", "= 2 - 1")).expect("source");
        made("the code under test", &run(&dir, &args));
        assert!(reused(&run(&dir, &args)), "{target}");

        let cleaned = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(["clean", "--cache"])
            .current_dir(&dir)
            .output()
            .expect("flick runs");
        assert!(cleaned.status.success(), "{cleaned:?}");
        assert!(!dir.join(".flick/verdicts").exists(), "{target}");
        made("after a clean", &run(&dir, &args));

        // a failure is neither kept nor hidden by the run that passed before
        fs::write(dir.join("fixtures/greeting.txt"), "bye").expect("fixture");
        for _ in 0..2 {
            expected += 1;
            let failed = run(&dir, &args);
            assert_eq!(failed.status.code(), Some(1), "{target}: {failed:?}");
            assert_eq!(runs(&dir), expected, "{target}");
        }
    }
}

#[test]
#[ignore = "needs Node and pnpm install"]
fn a_run_with_undeclared_reads_is_made_each_time() {
    let undeclared = counted("verdict-undeclared", "\n[test]\nenv = []\n", "()");
    let clock = project("verdict-clock");
    fs::write(
        clock.join("test/Test/Sample.fl"),
        r#"module Test.Sample exposing (tests)

import Test

now : Unit ->{IO} Float
foreign now from global "Date.now"
  arity 0

tests : List Test.Test
let tests = [Test.effect_test "after 1970" (task { Test.check (Test.equal true (now () > 0)) })]
"#,
    )
    .expect("suite");
    for (dir, why) in [
        (&undeclared, "`[test] inputs` declares none"),
        (&clock, "`Test.Sample.now`, which is the global `Date.now`"),
    ] {
        for _ in 0..2 {
            let out = run(dir, &["--timings"]);
            assert!(out.status.success(), "{out:?}");
            assert!(!reused(&out), "{out:?}");
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(stderr.contains(why), "{why}: {stderr}");
        }
    }
    assert_eq!(runs(&undeclared), 2);
}

#[test]
#[ignore = "needs Node and pnpm install"]
fn a_property_stands_only_for_its_seed_and_generator() {
    let dir = project("verdict-property");
    let suite = |range: &str| {
        let source = format!(
            "module Test.Sample exposing (tests)\n\nimport Gen\nimport Test\n\ntests : List Test.Test\nlet tests = [Test.property \"holds\" (Gen.int {range}) (fun n -> Test.equal n n)]\n"
        );
        fs::write(dir.join("test/Test/Sample.fl"), source).expect("suite");
    };
    suite("0 10");
    for _ in 0..2 {
        let unseeded = run(&dir, &["--timings"]);
        assert!(unseeded.status.success(), "{unseeded:?}");
        assert!(!reused(&unseeded), "{unseeded:?}");
        let stderr = String::from_utf8_lossy(&unseeded.stderr);
        assert!(stderr.contains("`--seed` fixes it"), "{stderr}");
    }
    assert!(!reused(&run(&dir, &["--seed", "1"])));
    assert!(reused(&run(&dir, &["--seed", "1"])));
    assert!(!reused(&run(&dir, &["--seed", "2"])));
    suite("0 20");
    assert!(!reused(&run(&dir, &["--seed", "1"])));
}

#[test]
#[ignore = "needs Node and pnpm install"]
fn a_run_that_timed_out_or_was_cancelled_is_made_again() {
    let dir = counted("verdict-cancelled", DECLARED, "Effect.never ()");
    for expected in 1..=2 {
        let late = run(&dir, &["--timeout", "300ms"]);
        assert_eq!(late.status.code(), Some(1), "{late:?}");
        assert_eq!(runs(&dir), expected, "{late:?}");
    }
    #[cfg(unix)]
    for expected in 3..=4 {
        let mut child = command(&dir, &[])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .expect("flick runs");
        let started = Instant::now();
        while runs(&dir) < expected {
            assert!(started.elapsed() < Duration::from_mins(1), "no run");
            thread::sleep(Duration::from_millis(20));
        }
        let pid = child.id().to_string();
        let sent = Command::new("kill").args(["-s", "INT", &pid]).status();
        assert!(sent.expect("kill").success());
        assert!(!child.wait().expect("flick ends").success());
    }
}

#[cfg(unix)]
#[test]
#[ignore = "needs Node and pnpm install"]
fn another_runner_makes_the_run_again() {
    use std::os::unix::fs::PermissionsExt;

    let dir = counted("verdict-runner", DECLARED, "()");
    assert!(run(&dir, &[]).status.success());
    assert!(reused(&run(&dir, &[])));
    let paths = env::var_os("PATH").expect("PATH");
    let node = env::split_paths(&paths)
        .map(|dir| dir.join("node"))
        .find(|path| path.is_file())
        .expect("node");
    let bin = dir.join("bin");
    fs::create_dir(&bin).expect("dir");
    fs::write(
        bin.join("node"),
        format!("#!/bin/sh\nexec '{}' \"$@\"\n", node.display()),
    )
    .expect("node");
    fs::set_permissions(bin.join("node"), fs::Permissions::from_mode(0o755)).expect("mode");
    // the variable itself is read only by the tests that declare it
    let path = env::join_paths([bin].into_iter().chain(env::split_paths(&paths))).expect("PATH");
    let out = command(&dir, &[])
        .env("PATH", path)
        .output()
        .expect("flick runs");
    assert!(out.status.success(), "{out:?}");
    assert_eq!(runs(&dir), 2, "{out:?}");
}
