//! CLI integration tests for `#1011`: startup project loading (`examples/mtl`),
//! `--project`, `:load`, `:module`, and `:reload`.

use std::env;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Output, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn run_repl_in(dir: &Path, args: &[&str], stdin_script: Option<&str>) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_flick"));
    cmd.arg("repl")
        .args(args)
        .current_dir(dir)
        .env("PATH", "")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if stdin_script.is_some() {
        cmd.stdin(Stdio::piped());
    } else {
        cmd.stdin(Stdio::null());
    }
    let mut child = cmd.spawn().expect("spawn flick repl");
    if let Some(script) = stdin_script {
        let mut stdin = child.stdin.take().expect("piped stdin");
        stdin
            .write_all(script.as_bytes())
            .expect("write repl stdin");
    }
    child.wait_with_output().expect("wait flick repl")
}

#[test]
fn examples_mtl_starts_with_app_plan_callable_and_type_reported() {
    let mtl_dir = repo_root().join("examples/mtl");
    let out = run_repl_in(
        &mtl_dir,
        &[
            "--eval",
            ":t App.Plan.plan",
            "--eval",
            "App.Plan.plan App.Plan.default_config [\"docs\", \"lint\"]",
        ],
        None,
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "examples/mtl repl failed: status={:?}\nstdout={stdout}\nstderr={stderr}",
        out.status
    );
    assert!(stderr.is_empty(), "unexpected stderr:\n{stderr}");
    assert!(
        !stdout.contains('\x1b'),
        "eval stdout must not contain ANSI escapes: {stdout:?}"
    );
    assert!(
        stdout.contains("{ budget : Float; overhead : Float } -> List String"),
        "expected `:t App.Plan.plan` signature in stdout:\n{stdout}"
    );
    assert!(
        stdout.contains("Some [\"docs\", \"lint\"]") && stdout.contains("remaining = 30.0"),
        "expected `App.Plan.plan` result in stdout:\n{stdout}"
    );
}

#[test]
fn repl_cli_supports_project_flag_module_privates_and_load_command() {
    let unique = format!(
        "flick-cli-repl-proj-{}-{}",
        process::id(),
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos())
    );
    let dir = env::temp_dir().join(unique);
    fs::create_dir_all(dir.join("src/App")).expect("create temp project");
    fs::write(
        dir.join("flick.toml"),
        "schema-version = 1\n\n[project]\nkind = \"lib\"\nsource-dir = \"src\"\n",
    )
    .expect("write flick.toml");
    fs::write(
        dir.join("src/App/Calc.fl"),
        "\
module App.Calc exposing (bump)

hidden_delta : Int
let hidden_delta = 9

bump : Int -> Int
let bump x = x + hidden_delta
",
    )
    .expect("write App/Calc.fl");
    let extra_file = dir.join("Extra.fl");
    fs::write(
        &extra_file,
        "\
module Extra exposing (quad)

quad : Int -> Int
let quad x = x * 4
",
    )
    .expect("write Extra.fl");

    let script = format!(
        "\
App.Calc.bump 1
:module App.Calc
hidden_delta + 1
:module -
:load {}
Extra.quad 3
:reload
:quit
",
        extra_file.display()
    );
    let project_arg = dir.to_string_lossy().into_owned();
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["--project", &project_arg, "repl"])
        .current_dir(repo_root())
        .env("PATH", "")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .and_then(|mut child| {
            child
                .stdin
                .take()
                .expect("stdin")
                .write_all(script.as_bytes())?;
            child.wait_with_output()
        })
        .expect("run flick --project repl");

    let _ = fs::remove_dir_all(&dir);

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "repl --project failed: status={:?}\nstdout={stdout}\nstderr={stderr}",
        out.status
    );
    assert!(stderr.is_empty(), "unexpected stderr:\n{stderr}");
    assert!(!stdout.contains('\x1b'));
    assert!(stdout.contains("10 : Int"), "stdout:\n{stdout}");
    assert!(
        stdout.contains("focused module App.Calc"),
        "stdout:\n{stdout}"
    );
    assert!(stdout.contains("loaded Extra"), "stdout:\n{stdout}");
    assert!(stdout.contains("12 : Int"), "stdout:\n{stdout}");
    assert!(stdout.contains("no changes to reload"), "stdout:\n{stdout}");
}
