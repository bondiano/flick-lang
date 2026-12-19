//! The REPL's `:test` against `flick test --target vm` on every VM tier: the
//! same list, report, seed, failure place and timeout; listing and filtered
//! runs start no unselected test; the accepted revision is what runs; the
//! session keeps `it`, its bindings and its jobs across a run and an interrupt.

use std::fs;
use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, ExitStatus, Output, Stdio};
use std::thread;
use std::time::Duration;

use crate::common::{APP, project};
use crate::vm::VM_TIERS;

const MAIN: &str = "module App.Main exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n";

const CALC: &str =
    "module App.Calc exposing (double)\n\ndouble : Int -> Int\nlet double n = n * 2\n";

/// The suite, its `noise` test writing `marker`; the line of `deliberate` is
/// [`DELIBERATE_LINE`].
fn suite(marker: &Path) -> String {
    let marker = marker.to_string_lossy().replace('\\', "\\\\");
    format!(
        r#"module App.CalcTest exposing (tests)

import App.Calc
import CallSite exposing (CallSite)
import Clock
import File
import Gen
import Host
import Test

/// A failure at the caller's place unless `actual` is `expected`.
expect : CallSite => Int -> Int -> Test.Assertion
let expect expected actual =
  if expected == actual then
    Test.Pass
  else
    Test.Failed (CallSite.place ++ ": expected " ++ show expected ++ ", got " ++ show actual)

wait : Int -> BigInt ->{{Host.Clock}} Unit
let rec wait remaining deadline =
  if remaining > 0 && Clock.monotonic_time_nanos () < deadline then
    wait (remaining - 1) deadline

tests : List Test.Test
let tests = [
  Test.test "doubles" (fun () -> expect 4 (App.Calc.double 2)),
  Test.test "deliberate" (fun () -> expect 5 (App.Calc.double 2)),
  Test.property "even" (Gen.int 0 100) (fun n -> Test.is_true "even" (App.Calc.double n % 2 == 0)),
  Test.timeout 1 (Test.effect_test "slow" (task {{
    wait 1000000 (Clock.monotonic_time_nanos () + 100000000n)
  }})),
  Test.effect_test "noise" (task {{
    provide File.node {{
      File.write_text "{marker}" "ran"
    }}
  }}),
  Test.effect_test "spins" (task {{
    wait 1000000000 (Clock.monotonic_time_nanos () + 20000000000n)
  }}),
]
"#
    )
}

const DELIBERATE_LINE: usize = 27;

fn fixture(name: &str) -> (PathBuf, PathBuf) {
    let dir = project(
        name,
        &[
            ("flick.toml", APP),
            ("src/App/Main.fl", MAIN),
            ("src/App/Calc.fl", CALC),
        ],
    );
    let marker = dir.join("noise.marker");
    fs::create_dir_all(dir.join("test/App")).expect("test dir");
    fs::write(dir.join("test/App/CalcTest.fl"), suite(&marker)).expect("write suite");
    (dir, marker)
}

pub(super) fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

pub(super) fn cli(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["test", "--target", "vm"])
        .args(args)
        .current_dir(dir)
        .env("PATH", "")
        .output()
        .expect("run flick test")
}

/// The reports without their run time, which differs between runs.
pub(super) fn timeless(report: &str) -> String {
    let lines = report.lines().map(|line| {
        if line.starts_with("  Time   ") {
            "  Time   _"
        } else {
            line
        }
    });
    lines.fold(String::new(), |text, line| text + line + "\n")
}

/// A live `flick repl` in a project, read up to the result of a phrase.
pub(super) struct Repl {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Repl {
    pub(super) fn start(dir: &Path) -> Self {
        let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
            // a failing run is an error, which ends a session read from a pipe
            .args(["repl", "--keep-going"])
            .current_dir(dir)
            .env("PATH", "")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn flick repl");
        let stdin = child.stdin.take().expect("piped stdin");
        let stdout = BufReader::new(child.stdout.take().expect("piped stdout"));
        Self {
            child,
            stdin,
            stdout,
        }
    }

    fn send(&mut self, line: &str) {
        writeln!(self.stdin, "{line}").expect("write to the repl");
        self.stdin.flush().expect("flush the repl");
    }

    /// The lines printed before `last`, which ends the answer.
    fn read_until(&mut self, last: &str) -> String {
        let mut printed = String::new();
        loop {
            let mut line = String::new();
            if self.stdout.read_line(&mut line).expect("read the repl") == 0 {
                let mut stderr = String::new();
                let _ = self
                    .child
                    .stderr
                    .take()
                    .map(|mut e| e.read_to_string(&mut stderr));
                panic!("the repl ended before `{last}`; it printed:\n{printed}\nstderr:\n{stderr}");
            }
            if line.trim_end() == last {
                return printed;
            }
            printed.push_str(&line);
        }
    }

    /// `command`'s output, then the value of `probe`, which must print `shown`.
    pub(super) fn run(&mut self, command: &str, probe: &str, shown: &str) -> String {
        self.send(command);
        self.send(probe);
        self.read_until(shown)
    }

    /// How the session ended, and its stderr.
    pub(super) fn quit(mut self) -> (ExitStatus, String) {
        self.send(":quit");
        drop(self.stdin);
        let output = self.child.wait_with_output().expect("wait for the repl");
        (output.status, text(&output.stderr))
    }
}

/// `report`'s first line names the revision that ran; the rest is the report.
fn split_revision(report: &str) -> (&str, &str) {
    report.split_once('\n').expect("a revision line")
}

#[test]
fn test_command_reports_what_flick_test_reports_on_every_tier() {
    let (dir, marker) = fixture("repl_test_command_parity");
    let mut repl = Repl::start(&dir);
    repl.run("let kept = 41", "kept + 1", "42 : Int");
    for tier in VM_TIERS {
        let tier_args = tier.join(" ");
        let selected = ["--seed", "3", "--filter", "d"];

        // listing names the same tests and runs none of them
        let _ = fs::remove_file(&marker);
        let listed = cli(&dir, &[tier, &["--list"]].concat());
        assert!(
            listed.status.success(),
            "{tier:?}: {}",
            text(&listed.stderr)
        );
        let shown = repl.run(&format!(":test {tier_args} --list"), "it", "42 : Int");
        let (revision, names) = split_revision(&shown);
        assert_eq!(revision, "tests of rev 1", "{tier:?}");
        assert_eq!(names, text(&listed.stdout), "{tier:?}");
        assert!(names.contains("App.CalcTest > noise\n"), "{names}");
        assert!(!marker.exists(), "{tier:?}: listing ran a test");

        // a filtered run reports the same and starts no other test
        let ran = cli(&dir, &[tier, &selected[..]].concat());
        assert_eq!(
            ran.status.code(),
            Some(1),
            "{tier:?}: {}",
            text(&ran.stderr)
        );
        let command = format!(":test {tier_args} {}", selected.join(" "));
        let shown = repl.run(&command, "it", "42 : Int");
        let (_, report) = split_revision(&shown);
        assert_eq!(timeless(report), timeless(&text(&ran.stdout)), "{tier:?}");
        let place = format!("App.CalcTest:{DELIBERATE_LINE}: expected 5, got 4");
        assert!(
            report.contains(&place),
            "{tier:?}: no `{place}` in\n{report}"
        );
        assert!(report.contains("seed: 3 (rerun with --seed 3)"), "{report}");
        assert!(!marker.exists(), "{tier:?}: a filtered-out test ran");

        // a test over its timeout fails as in `flick test`
        let ran = cli(&dir, &[tier, &["--seed", "3", "--filter", "slow"]].concat());
        let shown = repl.run(
            &format!(":test {tier_args} --seed 3 --filter slow"),
            "it",
            "42 : Int",
        );
        let (_, report) = split_revision(&shown);
        assert_eq!(timeless(report), timeless(&text(&ran.stdout)), "{tier:?}");
        assert!(
            report.contains("timed out after 1 ms"),
            "{tier:?}: {report}"
        );
    }
    let (status, stderr) = repl.quit();
    assert!(!status.success(), "a failed run is an error of the session");
    assert!(stderr.contains("tests of rev 1 failed"), "{stderr}");
}

#[test]
fn test_command_runs_the_accepted_revision_until_reload() {
    let (dir, _) = fixture("repl_test_command_revision");
    let mut repl = Repl::start(&dir);
    repl.run("let kept = 41", "kept + 1", "42 : Int");
    let suite_path = dir.join("test/App/CalcTest.fl");
    let accepted = fs::read_to_string(&suite_path).expect("read suite");
    fs::write(&suite_path, accepted.replace("\"doubles\"", "\"edited\"")).expect("edit suite");

    let shown = repl.run(":test --list --filter d", "it", "42 : Int");
    assert_eq!(
        shown,
        "tests of rev 1 (the files changed since; `:reload` to test them)\n\
         App.CalcTest > doubles\nApp.CalcTest > deliberate\n"
    );
    let reloaded = repl.run(":reload", "kept", "41 : Int");
    assert_eq!(
        reloaded,
        "accepted test files test/App/CalcTest.fl (rev 2)\n"
    );
    let shown = repl.run(":test --list --filter d", "it", "41 : Int");
    assert_eq!(
        shown,
        "tests of rev 2\nApp.CalcTest > edited\nApp.CalcTest > deliberate\n"
    );
    let (status, stderr) = repl.quit();
    assert!(status.success(), "{status}: {stderr}");
}

#[cfg(unix)]
#[test]
fn interrupting_a_test_keeps_the_session_and_its_jobs() {
    let (dir, _) = fixture("repl_test_command_interrupt");
    let mut repl = Repl::start(&dir);
    repl.run("let kept = 41", "kept + 1", "42 : Int");
    let started = repl.run(":bg task { loop { () } }", "kept", "41 : Int");
    assert_eq!(started, "[1] started\n");

    repl.send(":test --filter spins");
    thread::sleep(Duration::from_millis(1500));
    let pid = repl.child.id().to_string();
    let status = Command::new("kill").args(["-s", "INT", &pid]).status();
    assert!(status.expect("send SIGINT").success());
    repl.send("it");
    let shown = repl.read_until("41 : Int");
    assert!(shown.contains("App.CalcTest > spins"), "{shown}");
    assert!(shown.contains("interrupted"), "{shown}");

    let jobs = repl.run(":jobs", "kept + 2", "43 : Int");
    assert!(jobs.contains("[1]") && jobs.contains("running"), "{jobs}");
    let (_, stderr) = repl.quit();
    assert!(stderr.contains("interrupted"), "{stderr}");
}
