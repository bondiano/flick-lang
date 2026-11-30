//! CLI integration tests verifying that wiring live-session completion into
//! `flick repl` preserves clean non-TTY piped execution with zero ANSI escapes.

use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Output, Stdio};

fn run_repl_piped(input: &str) -> Output {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_flick"));
    cmd.args(["repl"])
        .current_dir(&repo)
        .env("PATH", "")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd.spawn().expect("spawn flick repl");
    {
        let mut stdin = child.stdin.take().expect("piped stdin");
        stdin.write_all(input.as_bytes()).expect("write repl input");
    }
    child.wait_with_output().expect("wait flick repl")
}

#[test]
fn piped_repl_session_with_definitions_and_commands_emits_zero_ansi() {
    let script = "\
let counter = 1
let user = { name = \"ada\"; age = 36 }
counter + user.age
:t counter
:browse List
:quit
";
    let out = run_repl_piped(script);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "repl failed: status={:?}\nstdout={stdout}\nstderr={stderr}",
        out.status
    );
    assert!(stderr.is_empty(), "unexpected stderr:\n{stderr}");
    assert!(
        !stdout.contains('\x1b'),
        "piped stdout contained ANSI escape sequences: {stdout:?}"
    );
    assert!(stdout.contains("37 : Int"), "stdout:\n{stdout}");
    assert!(stdout.contains("Int"), "stdout:\n{stdout}");
    assert!(stdout.contains("map"), "stdout:\n{stdout}");
}

#[test]
fn eval_mode_remains_clean_and_ansi_free_with_completion_enabled() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "repl",
            "--eval",
            "let counter = 41",
            "--eval",
            "counter + 1",
        ])
        .current_dir(&repo)
        .env("PATH", "")
        .output()
        .expect("run flick repl --eval");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "eval failed: status={:?}\nstdout={stdout}\nstderr={stderr}",
        out.status
    );
    assert!(stderr.is_empty(), "unexpected stderr:\n{stderr}");
    assert!(!stdout.contains('\x1b'));
    assert_eq!(stdout.lines().collect::<Vec<_>>(), ["42 : Int"]);
}
