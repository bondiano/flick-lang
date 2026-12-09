//! CLI integration tests for `:backend` selection in `flick repl`.

use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

use super::{run_repl_piped_args, stderr, stdout};

#[test]
fn repl_backend_command_reports_vm_and_recovers_after_unavailable_backend() {
    let script = "\
:backend
:backend go
:backend nonexistent
1 + 2
:backend vm
3 + 4
:quit
";
    let out = run_repl_piped_args(&["--keep-going"], script);
    assert_eq!(
        out.status.code(),
        Some(1),
        "expected exit code 1 after unavailable `:backend` errors: status={:?}\nstdout={}\nstderr={}",
        out.status,
        stdout(&out),
        stderr(&out)
    );
    let out_text = stdout(&out);
    let err_text = stderr(&out);
    assert!(
        err_text.contains("failed to spawn session runner `go`"),
        "expected clean runner spawn failure for `:backend go` with empty PATH, got stderr:\n{err_text}"
    );
    assert!(
        err_text.contains("nonexistent"),
        "expected clean rejection for unknown `:backend nonexistent`, got stderr:\n{err_text}"
    );
    let lines: Vec<&str> = out_text.lines().collect();
    assert!(
        lines
            .first()
            .is_some_and(|l| l.starts_with("* vm") && l.contains("live")),
        "expected `* vm` with mode and version in `:backend` listing:\nstdout={out_text}\nstderr={err_text}"
    );
    assert!(
        lines.ends_with(&["3 : Int", "switched backend to vm", "7 : Int"]),
        "unexpected trailing stdout lines:\n{out_text}\nstderr:\n{err_text}"
    );
}

#[test]
fn repl_restart_and_rerun_follow_unified_three_step_policy() {
    let script = "\
import Platform
import Ref
let triple = (* 3)
let! xs = task { Platform.stdout_line \"once-cli\"; [1, 2, 3] }
let! r = Ref.make 7
:t r
:restart
:t r
List.map triple xs
Ref.get r
:rerun 5
Ref.get r
:quit
";
    let out = run_repl_piped_args(&["--keep-going"], script);
    assert_eq!(
        out.status.code(),
        Some(1),
        "expected exit 1 because using lost `r` before :rerun produces an error:\nstdout={}\nstderr={}",
        stdout(&out),
        stderr(&out)
    );
    let out_text = stdout(&out);
    let err_text = stderr(&out);

    assert_eq!(
        out_text.matches("once-cli").count(),
        1,
        "effectful `let!` must NOT re-run during `:restart`:\nstdout={out_text}\nstderr={err_text}"
    );
    assert!(
        out_text.contains("restarted vm; restored 3 declarations, 1 value; lost: r"),
        "expected unified restore summary line:\nstdout={out_text}\nstderr={err_text}"
    );
    assert!(
        out_text.contains("[3, 6, 9] : List Int"),
        "expected restored declaration and plain-data `let!` to work:\nstdout={out_text}"
    );
    assert_eq!(
        out_text.matches("Ref Int").count(),
        2,
        "expected `:t r` to remain `Ref Int` before and after `:restart`:\nstdout={out_text}"
    );
    assert!(
        err_text.contains("`r`") && err_text.contains(":rerun 5"),
        "expected lost-binding diagnostic naming `:rerun 5` in stderr:\n{err_text}"
    );
    assert!(
        out_text.contains("7 : Int"),
        "expected `:rerun 5` to recreate `r` and evaluate `Ref.get r` -> `7 : Int`:\nstdout={out_text}\nstderr={err_text}"
    );
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn repl_backend_js_runs_live_node_session_end_to_end() {
    let script = "\
:backend js
import Platform
let xs = [1, 2, 3]
List.map (* 2) xs
let! y = task { Platform.stdout_line \"once\"; 41 }
y + 1
y + 2
type error Boom = Boom String
task { Fail.fail (Boom \"oops\") }
y + 3
todo \"boom\"
1 + 2
:quit
";
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--keep-going"])
        .current_dir(&repo)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(script.as_bytes())
        .expect("write script");
    let out = child.wait_with_output().expect("wait flick repl");
    assert_eq!(
        out.status.code(),
        Some(1),
        "expected exit code 1 after intentional errors: status={:?}\nstdout={}\nstderr={}",
        out.status,
        stdout(&out),
        stderr(&out)
    );
    let out_text = stdout(&out);
    let err_text = stderr(&out);
    let lines: Vec<&str> = out_text.lines().collect();
    assert_eq!(
        lines,
        [
            "switched backend to js (live)",
            "[2, 4, 6] : List Int",
            "once",
            "42 : Int",
            "43 : Int",
            "44 : Int",
            "3 : Int",
        ],
        "unexpected stdout:\n{out_text}\nstderr:\n{err_text}"
    );
    assert!(
        err_text.contains("Boom") && err_text.contains("oops"),
        "expected typed failure in stderr:\n{err_text}"
    );
    assert!(
        err_text.contains("<repl:"),
        "expected source-mapped `<repl:N>` trace in stderr:\n{err_text}"
    );
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn repl_backend_js_recovers_automatically_after_mid_phrase_process_exit() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "repl",
            "--keep-going",
            "--eval",
            ":backend js",
            "--eval",
            "import Platform",
            "--eval",
            "let inc = (+ 1)",
            "--eval",
            "let! n = task { Platform.stdout_line \"once-js-exit\"; 41 }",
            "--eval",
            "let! f = task { (+ 2) }",
            "--eval",
            "exit_now : Int -> Unit\nforeign pure exit_now from \"node:process\" \"exit\"",
            "--eval",
            "exit_now 1",
            "--eval",
            "inc n",
            "--eval",
            "f 1",
        ])
        .current_dir(&repo)
        .output()
        .expect("run flick repl");
    let out_text = stdout(&out);
    let err_text = stderr(&out);

    assert_eq!(
        out_text.matches("once-js-exit").count(),
        1,
        "effectful `let!` must run once and never replay on crash recovery:\nstdout={out_text}\nstderr={err_text}"
    );
    assert!(
        err_text.contains("crashed") && err_text.contains("restarted js (live)"),
        "expected crash + automatic restart report in stderr:\n{err_text}"
    );
    assert!(
        out_text.contains("42 : Int"),
        "expected `inc n` -> `42 : Int` after automatic recovery:\nstdout={out_text}\nstderr={err_text}"
    );
    assert!(
        err_text.contains("`f`") && err_text.contains(":rerun 4"),
        "expected lost-binding `:rerun 4` hint for `f`:\nstderr={err_text}"
    );
}
