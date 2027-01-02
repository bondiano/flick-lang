//! A program built for the go target ends as one on Node does: the exit
//! code follows its outcome, and SIGINT or SIGTERM close its scopes before
//! it exits with 130 or 143. Ignored by default: part of `just e2e`, needs
//! Go.

mod common;

use std::fs;
use std::io::{BufRead, BufReader};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

use common::{APP, flick, flick_in, project};
use flick_core::build::go::executable;

/// An app that prints `started`, waits for a signal and prints `cleanup`
/// when its scope closes.
const WAITING: &str = "module App.Main exposing (main)

import Host
import Resource
import Platform
import Effect

main : Unit ->{Host.Console, Async; AppError} Unit
let main () =
  scope {
    Resource.acquire_release (task { Platform.stdout_line \"started\" }) (fun _ -> Platform.stdout_line \"cleanup\")
    Effect.never ()
  }
";

#[cfg(unix)]
fn signal(child: &Child, name: &str) {
    Command::new("kill")
        .args(["-s", name, &child.id().to_string()])
        .status()
        .expect("kill");
}

/// Lines of the child's stdout as they come.
fn lines(child: &mut Child) -> mpsc::Receiver<String> {
    let (tx, rx) = mpsc::channel();
    let stdout = child.stdout.take().expect("piped stdout");
    thread::spawn(move || {
        for line in BufReader::new(stdout).lines().map_while(Result::ok) {
            if tx.send(line).is_err() {
                break;
            }
        }
    });
    rx
}

#[test]
#[ignore = "needs Go"]
fn unchanged_go_build_reuses_and_restores_its_executable() {
    let main = "module App.Main exposing (main)\n\nimport Host\nimport Platform\nmain : Unit ->{Host.Console; AppError} Unit\nlet main () = Platform.stdout_line \"hi\"\n";
    let dir = project(
        "go_build_noop",
        &[("flick.toml", APP), ("src/App/Main.fl", main)],
    );
    let binary = dir.join("dist").join(executable("main"));
    assert!(
        flick_in(&dir, &["build", "--target", "go"])
            .status
            .success()
    );
    let before = fs::metadata(&binary)
        .expect("binary")
        .modified()
        .expect("mtime");
    let repeated = flick_in(&dir, &["build", "--target", "go"]);
    assert!(repeated.status.success(), "{repeated:?}");
    assert_eq!(
        fs::metadata(&binary)
            .expect("binary")
            .modified()
            .expect("mtime"),
        before
    );
    fs::remove_file(&binary).expect("remove binary");
    // the executable is an artifact of the cached build, not built again
    let restored = flick_in(&dir, &["build", "--target", "go"]);
    assert!(restored.status.success(), "{restored:?}");
    assert!(String::from_utf8_lossy(&restored.stderr).contains("Restoring cached artifacts"));
    assert!(binary.is_file());
}

#[test]
#[ignore = "needs Go"]
fn exit_codes_follow_the_outcome_and_signals() {
    let fail = "module App.Main exposing (main)\n\nimport App\n\nmain : Unit ->{; AppError} Unit\nlet main () = App.fail \"nope\"\n";
    let done = WAITING.replace("Effect.never ()", "()");
    let mut cases: Vec<(&str, &str, Option<&str>, i32)> = vec![
        ("go_exit_ok", &done, None, 0),
        ("go_exit_fail", fail, None, 1),
    ];
    // windows has no signals to send another process: Go reads a console's
    // Ctrl+C and close as SIGINT and SIGTERM, which only a console delivers
    if cfg!(unix) {
        cases.push(("go_exit_int", WAITING, Some("INT"), 130));
        cases.push(("go_exit_term", WAITING, Some("TERM"), 143));
    }
    for (name, source, signal_name, expected) in cases {
        let dir = project(name, &[("flick.toml", APP), ("src/App/Main.fl", source)]);
        let build = flick_in(&dir, &["build", "--target", "go"]);
        assert!(build.status.success(), "{name}: {build:?}");
        let mut child = Command::new(dir.join("dist").join(executable("main")))
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("the executable runs");
        let rx = lines(&mut child);
        if let Some(s) = signal_name {
            let started = rx.recv_timeout(Duration::from_mins(1));
            assert_eq!(started.as_deref(), Ok("started"), "{name}");
            #[cfg(unix)]
            signal(&child, s);
            #[cfg(not(unix))]
            let _ = s;
            let cleanup = rx.recv_timeout(Duration::from_mins(1));
            assert_eq!(
                cleanup.as_deref(),
                Ok("cleanup"),
                "{name}: the scope closes"
            );
        }
        let status = child.wait().expect("wait");
        assert_eq!(status.code(), Some(expected), "{name}");
    }
}

/// A project that emits go: `flick run` starts its executable with the
/// arguments, and `flick test` runs its tests in one executable, as the
/// node runner reports them.
#[test]
#[ignore = "needs Go"]
fn run_and_test_use_the_go_executable() {
    let config = format!("{APP}test-dir = \"test\"\n\n[build]\ntarget = \"go\"\n");
    let main = "module App.Main exposing (main)\n\nimport Host\nimport Platform\n\nmain : Unit ->{Host.Arguments, Host.Console; AppError} Unit\nlet main () = Platform.stdout_line (String.join \",\" (Platform.args ()))\n";
    let tests = "module App.MainTest exposing (tests)

import Test exposing (..)
import Gen

tests : List Test
let tests = [
  test \"adds\" (fun () -> equal 4 (2 + 2)),
  property \"small\" (Gen.int 0 9) (fun x -> is_true \"too big\" (x < 5)),
  effect_test \"typed\" (task { check (equal \"a\" \"b\") })
]
";
    let dir = project(
        "go_run_test",
        &[
            ("flick.toml", &config),
            ("src/App/Main.fl", main),
            ("test/App/MainTest.fl", tests),
        ],
    );
    let run = flick_in(&dir, &["run", "--", "a", "b"]);
    assert_eq!(String::from_utf8_lossy(&run.stdout), "a,b\n", "{run:?}");
    let test = flick_in(&dir, &["test", "--seed", "7", "--reporter", "json"]);
    assert_eq!(test.status.code(), Some(1), "{test:?}");
    let report: serde_json::Value = serde_json::from_slice(&test.stdout).expect("JSON report");
    assert_eq!(
        report,
        serde_json::json!({
            "seed": 7, "passed": 1, "failed": 2,
            "tests": [
                {"name": "App.MainTest > adds", "status": "passed"},
                {"name": "App.MainTest > small", "status": "failed", "place": "App.MainTest:9", "kind": "assertion", "message": "too big (case 1: 7)"},
                {"name": "App.MainTest > typed", "status": "failed", "place": "App.MainTest:10", "kind": "assertion", "message": "expected \"a\", got \"b\""}
            ]
        })
    );
    assert!(dir.join(".flick/test").join(executable("test")).is_file());
}

/// Failing tests read the same on Node and as a Go executable: the kind of
/// each failure, its message and the case of a property, whatever it holds.
#[test]
#[ignore = "needs Go and Node"]
fn failures_report_alike_on_both_targets() {
    let tests = "module App.MainTest exposing (tests)

import Test exposing (..)
import Resource
import Gen

type error Boom = Boom String Int

fails : a -> Assertion
let fails _ = is_true \"no\" false

tests : List Test
let tests = [
  test \"floats\" (fun () -> equal [1.5, -0.0] [1.5, 0.0 / 0.0]),
  effect_test \"typed\" (task { from_result (Err (Boom \"x\" 1)) }),
  effect_test \"defect\" (task { ignore (Int.unsafe_div 1 (List.length [])) }),
  effect_test \"cleanup\" (task {
    let _r = Resource.acquire_release (task { 1 }) (fun _ -> ignore (Int.unsafe_rem 1 (List.length [])))
    from_result (Err (Boom \"y\" 2))
  }),
  property \"draws\" (Gen.pair (Gen.int 0 100) (Gen.list 3 (Gen.string 4))) (fun (n, _) -> is_true \"small\" (n < 30)),
  property \"numbers\" (Gen.constant [0.0 / 0.0, -0.0]) fails,
  property \"values\" (Gen.constant ([5n], { a = (); b = Some (Ok 1 : Result String Int) })) fails,
  property \"functions\" (Gen.constant [fun x -> x + 1]) fails
]
";
    let dir = project(
        "go_report_alike",
        &[
            ("flick.toml", &format!("{APP}test-dir = \"test\"\n")),
            (
                "src/App/Main.fl",
                "module App.Main exposing (main)\n\nmain : Unit ->{} Unit\nlet main () = ()\n",
            ),
            ("test/App/MainTest.fl", tests),
        ],
    );
    let run = |emit| {
        flick_in(
            &dir,
            &[
                "test",
                "--seed",
                "42",
                "--target",
                emit,
                "--reporter",
                "json",
            ],
        )
    };
    let (js, go) = (run("js"), run("go"));
    assert_eq!(js.status.code(), Some(1), "{js:?}");
    assert_eq!(go.status.code(), Some(1), "{go:?}");
    let js_report: serde_json::Value =
        serde_json::from_slice(&js.stdout).expect("Node JSON report");
    let go_report: serde_json::Value = serde_json::from_slice(&go.stdout).expect("Go JSON report");
    assert_eq!(go_report, js_report);
    assert_eq!(js_report["tests"][0]["place"], "App.MainTest:14");
    assert_eq!(js_report["tests"][1]["place"], "App.MainTest:15");
    assert_eq!(js_report["tests"][7]["place"], "App.MainTest:24");
    assert_eq!(
        js_report["tests"][7]["message"],
        "no (case 0: [\"<function>\"])"
    );
}

const PLACE_MANUAL: &str = "\
module App.PlaceTest exposing (tests)

import Gen
import Layer
import Test

tests : List Test.Test
let tests = [
  Test.test \"ok\" (fun () -> Test.equal 1 1),
  Test.skip (Test.test \"skipped\" (fun () -> Test.equal 1 2)),
  Test.test \"pure_fail\" (fun () -> Test.equal 5 4),
  Test.effect_test \"effect_fail\" (task { Test.check (Test.equal \"a\" \"b\") }),
  Test.group \"nested\" [
    Test.property \"prop_fail\" (Gen.int 0 9) (fun n -> Test.is_true \"too big\" (n < 0)),
  ],
]
";

const PLACE_SUITE: &str = "\
module App.SuitePlaceTest exposing (tests)

import Layer
import Test

tests : List Test.Test
let tests = [
  Test.suite \"svc\" Layer.empty [
    Test.it \"suite_ok\" (task { Test.check (Test.equal 1 1) }),
    Test.it \"suite_fail\" (task { Test.check (Test.equal 2 3) }),
  ],
]
";

const PLACE_BLOCK: &str = "\
module App.BlockPlaceTest

import Test exposing (expect, to)

suite \"outer\" {
  suite \"inner\" {
    test \"block_fail\" {
      expect 4 |> to.equal 5
    }
  }
}
";

fn run_failing_json_test(dir: &Path, target: &str, runtime: Option<&str>) -> serde_json::Value {
    let mut args = vec!["test", "--target", target];
    if let Some(rt) = runtime {
        args.extend(["--runtime", rt]);
    }
    args.extend(["--seed", "7", "--reporter", "json"]);
    let out = flick_in(dir, &args);
    assert_eq!(out.status.code(), Some(1), "{args:?}: {out:?}");
    serde_json::from_slice(&out.stdout).expect("JSON report")
}

/// Failing `Test.test`, `Test.effect_test`, `Test.property`, `Test.suite`/`Test.it`,
/// and nested `suite`/`test` blocks report the same declaration `Module:line`
/// across JS (`rt` and `effect`), Go, and VM (for the VM-supported module).
#[test]
#[ignore = "needs Go and Node"]
fn declaration_place_matches_across_vm_js_and_go() {
    let main_fl = "module App.Main exposing (main)\n\nmain : Unit ->{} Unit\nlet main () = ()\n";
    let vm_dir = project(
        "place_parity_vm_js_go",
        &[
            ("flick.toml", &format!("{APP}test-dir = \"test\"\n")),
            ("src/App/Main.fl", main_fl),
            ("test/App/PlaceTest.fl", PLACE_MANUAL),
            ("test/App/BlockPlaceTest.fl", PLACE_BLOCK),
        ],
    );
    let vm_json = run_failing_json_test(&vm_dir, "vm", None);
    let js_rt = run_failing_json_test(&vm_dir, "js", Some("rt"));
    let js_eff = run_failing_json_test(&vm_dir, "js", Some("effect"));
    let go_json = run_failing_json_test(&vm_dir, "go", None);
    assert_eq!(js_rt, vm_json, "JS rt vs VM");
    assert_eq!(js_eff, vm_json, "JS effect vs VM");
    assert_eq!(go_json, vm_json, "Go vs VM");

    let suite_dir = project(
        "place_parity_suite_js_go",
        &[
            ("flick.toml", &format!("{APP}test-dir = \"test\"\n")),
            ("src/App/Main.fl", main_fl),
            ("test/App/SuitePlaceTest.fl", PLACE_SUITE),
        ],
    );
    let suite_rt = run_failing_json_test(&suite_dir, "js", Some("rt"));
    let suite_eff = run_failing_json_test(&suite_dir, "js", Some("effect"));
    let suite_go = run_failing_json_test(&suite_dir, "go", None);
    assert_eq!(suite_eff, suite_rt, "suite effect vs rt");
    assert_eq!(suite_go, suite_rt, "suite go vs rt");
    assert!(suite_rt["tests"][0].get("place").is_none());
    assert_eq!(suite_rt["tests"][1]["place"], "App.SuitePlaceTest:10");
}

#[test]
#[ignore = "needs Go and Node"]
fn human_results_stream_after_cleanup() {
    let tests = r#"module App.TestOutput exposing (tests)

import Test
import Resource
import Platform

tests : List Test.Test
let tests =
  [
    Test.effect_test "first" (task {
      let _resource = Resource.acquire_release (task { () }) (fun _ -> Platform.stdout_line "first-cleaned")
      ()
    }),
    Test.effect_test "second" (task { Platform.stdout_line "second-started" })
  ]
"#;
    for emit in ["js", "go"] {
        let dir = project(
            &format!("test_output_{emit}"),
            &[
                ("flick.toml", &format!("{APP}test-dir = \"test\"\n")),
                (
                    "src/App/Main.fl",
                    "module App.Main exposing (main)\n\nmain : Unit ->{} Unit\nlet main () = ()\n",
                ),
                ("test/App/TestOutput.fl", tests),
            ],
        );
        for jobs in ["1", "2"] {
            let output = flick_in(
                &dir,
                &[
                    "test", "--target", emit, "--jobs", jobs, "--color", "always", "--seed", "7",
                ],
            );
            assert!(output.status.success(), "{emit}, jobs={jobs}: {output:?}");
            let text = String::from_utf8(output.stdout).expect("UTF-8 output");
            let position = |needle: &str| {
                text.find(needle)
                    .unwrap_or_else(|| panic!("{needle:?}: {text}"))
            };
            assert_eq!(text.matches("\x1b[32m✓\x1b[0m").count(), 2, "{text}");
            assert_eq!(text.matches("App.TestOutput > first").count(), 1, "{text}");
            assert_eq!(text.matches("App.TestOutput > second").count(), 1, "{text}");
            assert_eq!(text.matches("  Tests  ").count(), 1, "{text}");
            assert!(
                text.contains("\x1b[32m2\x1b[0m passed · \x1b[2m0\x1b[0m failed · 2 total"),
                "{text}"
            );
            let first = position("App.TestOutput > first");
            let second = position("App.TestOutput > second");
            let summary = position("  Tests  ");
            assert!(
                position("first-cleaned") < first && first < summary,
                "{text}"
            );
            assert!(
                position("second-started") < second && second < summary,
                "{text}"
            );
            if jobs == "1" {
                assert!(first < position("second-started"), "{text}");
            }
        }
    }
}

/// A module that drops out of the program leaves no Go file in the directory
/// an earlier build wrote: `go build` compiles every file of the package, and
/// that one names what the program no longer has. Files no build wrote stay.
#[test]
#[ignore = "needs Go"]
fn a_module_that_drops_out_leaves_no_go_file_behind() {
    let with = "module A exposing (main)\nimport B\nimport Host\nimport Platform\nmain : Unit ->{Host.Console; AppError} Unit\nlet main () = Platform.stdout_line (Int.to_string (B.twice 21))\n";
    let without = "module A exposing (main)\n\nimport Host\nimport Platform\nmain : Unit ->{Host.Console; AppError} Unit\nlet main () = Platform.stdout_line (Int.to_string 42)\n";
    let b = "module B exposing (twice)\ntwice : Int -> Int\nlet twice x = Int.max (x * 2) 0\n";
    let mine = ["out/notes.txt", "out/go/main/notes.txt"];
    let dir = project(
        "go_dropped_module",
        &[
            ("A.fl", with),
            ("B.fl", b),
            (mine[0], "mine"),
            (mine[1], "mine"),
        ],
    );
    let build = |source: &str, profile: &str| {
        fs::write(dir.join("A.fl"), source).expect("write");
        let args = [
            "build",
            "A.fl",
            "--target",
            "go",
            "--profile",
            profile,
            "--out-dir",
            "out",
            "--allow-tool",
            "go",
        ];
        let built = flick_in(&dir, &args);
        assert!(built.status.success(), "{profile}: {built:?}");
        ["m_B", "m_A"].map(|module| {
            let package = dir.join("out/go/main").join(module);
            package.join(format!("{module}.go")).is_file()
        })
    };
    assert_eq!(build(with, "debug"), [true, true]);
    assert_eq!(build(without, "debug"), [false, true]);
    assert_eq!(build(without, "release"), [false, true]);
    assert_eq!(build(with, "debug"), [true, true]);
    for file in mine {
        assert_eq!(fs::read_to_string(dir.join(file)).expect(file), "mine");
    }
}

#[test]
#[ignore = "needs Go"]
fn startup_initializes_only_reached_runtime_parts() {
    let dir = project("go_startup_inittrace", &[]);
    let out_dir = dir.join("out");
    let out_str = out_dir.to_str().expect("UTF-8 temp path");
    let build = flick(&[
        "build",
        "tools/bench/startup.fl",
        "--target",
        "go",
        "--allow-tool",
        "go",
        "--profile",
        "release",
        "--out-dir",
        out_str,
    ]);
    assert!(build.status.success(), "{build:?}");

    let binary = out_dir.join(executable("main"));
    let run = Command::new(&binary)
        .env("GODEBUG", "inittrace=1")
        .output()
        .expect("startup binary runs");
    assert!(run.status.success(), "{run:?}");
    assert_eq!(String::from_utf8_lossy(&run.stdout), "ok\n");

    let stderr = String::from_utf8(run.stderr).expect("UTF-8 inittrace");
    let init_lines: Vec<&str> = stderr
        .lines()
        .filter(|line| line.starts_with("init "))
        .collect();
    assert!(
        !init_lines.is_empty() && init_lines.len() <= 30,
        "expected 1..=30 initialized Go packages for startup.fl, got {}:\n{stderr}",
        init_lines.len()
    );
    let flickrt_line = init_lines
        .iter()
        .copied()
        .find(|line| line.starts_with("init flick.app/flickrt "))
        .unwrap_or_else(|| panic!("missing flick.app/flickrt inittrace line:\n{stderr}"));
    let allocs_field = flickrt_line
        .rsplit(", ")
        .next()
        .and_then(|part| part.strip_suffix(" allocs"))
        .and_then(|num| num.parse::<usize>().ok())
        .unwrap_or_else(|| panic!("malformed inittrace allocs in `{flickrt_line}`"));
    assert!(
        allocs_field <= 100,
        "expected flickrt init to perform <= 100 allocations, got {allocs_field} in `{flickrt_line}`"
    );
}
