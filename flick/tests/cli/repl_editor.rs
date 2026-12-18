//! CLI integration tests for `#1006` REPL editor ergonomics:
//! - Non-TTY piped input (`echo '1 + 1' | flick repl`) emits zero ANSI escapes.
//! - `:paste` ingests a 30+ line multi-declaration module body and defines every name.
//! - `:paste` terminated by EOF (Ctrl-D) still evaluates the block.
//! - `:set editmode vi` persists in the REPL config across process restarts.

use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::{env, process};

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn temp_dir(label: &str) -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("flick-repl-editor-{label}-{}-{id}", process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn run_repl_piped_with_env(input: &str, extra_env: &[(&str, &Path)]) -> Output {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_flick"));
    cmd.args(["repl"])
        .current_dir(&repo)
        .env("PATH", "")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for (key, val) in extra_env {
        cmd.env(key, val);
    }
    let mut child = cmd.spawn().expect("spawn flick repl");
    {
        let mut stdin = child.stdin.take().expect("piped stdin");
        stdin.write_all(input.as_bytes()).expect("write repl input");
    }
    child.wait_with_output().expect("wait flick repl")
}

#[test]
fn non_tty_pipe_evaluates_and_emits_zero_ansi_escapes() {
    let out = run_repl_piped_with_env("1 + 1\n", &[]);
    assert!(
        out.status.success(),
        "repl failed: status={:?}\nstdout={}\nstderr={}",
        out.status,
        stdout(&out),
        stderr(&out)
    );
    let out_text = stdout(&out);
    let err_text = stderr(&out);
    assert!(err_text.is_empty(), "unexpected stderr:\n{err_text}");
    assert!(
        !out_text.contains('\x1b'),
        "piped stdout contained ANSI escape codes: {out_text:?}"
    );
    assert!(
        !err_text.contains('\x1b'),
        "piped stderr contained ANSI escape codes: {err_text:?}"
    );
    assert_eq!(out_text.lines().collect::<Vec<_>>(), ["2 : Int"]);
}

#[test]
fn paste_mode_defines_every_name_in_30_line_module_body() {
    let module_body = "\
type Shape =
  | Circle Int
  | Rect Int Int
  | Square Int

type Label =
  | Named String Int

double : Int -> Int
let double =
  (* 2)

square : Int -> Int
let square n =
  n * n

area : Shape -> Int
let area s =
  match s with
  | Circle r -> 3 * square r
  | Rect w h -> w * h
  | Square side -> square side

perimeter : Shape -> Int
let perimeter s =
  match s with
  | Circle r -> 6 * r
  | Rect w h -> double (w + h)
  | Square side -> 4 * side

describe : Label -> Int
let describe lbl =
  match lbl with
  | Named _ score -> score + 1

let unit_square = Square 5
let sample_rect = Rect 3 4
";
    assert!(
        module_body.lines().count() >= 30,
        "test block should have at least 30 lines, got {}",
        module_body.lines().count()
    );

    let script = format!(
        ":paste\n\
         {module_body}\
         :end\n\
         area (Circle 2)\n\
         area sample_rect\n\
         perimeter unit_square\n\
         describe (Named \"ok\" 41)\n\
         :quit\n"
    );

    let out = run_repl_piped_with_env(&script, &[]);
    assert!(
        out.status.success(),
        "repl failed: status={:?}\nstdout={}\nstderr={}",
        out.status,
        stdout(&out),
        stderr(&out)
    );
    let out_text = stdout(&out);
    let err_text = stderr(&out);
    assert!(err_text.is_empty(), "unexpected stderr:\n{err_text}");
    assert!(!out_text.contains('\x1b'));
    assert_eq!(
        out_text.lines().collect::<Vec<_>>(),
        ["12 : Int", "12 : Int", "20 : Int", "42 : Int"]
    );
}

#[test]
fn paste_mode_submits_on_eof_without_end_marker() {
    let script = "\
:paste
let a = 19
let b = 23
let sum = a + b
";
    let out = run_repl_piped_with_env(script, &[]);
    assert!(
        out.status.success(),
        "repl failed on EOF-terminated paste: status={:?}\nstdout={}\nstderr={}",
        out.status,
        stdout(&out),
        stderr(&out)
    );
    assert!(
        stderr(&out).is_empty(),
        "unexpected stderr: {}",
        stderr(&out)
    );
}

#[test]
fn eval_paste_reports_clear_error_instead_of_unknown_command() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--eval", ":paste"])
        .current_dir(&repo)
        .env("PATH", "")
        .env("NO_COLOR", "1")
        .output()
        .expect("run flick repl --eval :paste");
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(
        err.contains("`:paste` is only available in interactive terminal or piped sessions"),
        "expected clear :paste error, got: {err}"
    );
    assert!(!err.contains("unknown command"), "{err}");
}

#[test]
fn set_editmode_persists_across_restarts() {
    let cfg_dir = temp_dir("cfg");

    let first = run_repl_piped_with_env(
        ":set editmode vi\n:quit\n",
        &[("FLICK_CONFIG_DIR", &cfg_dir)],
    );
    assert!(
        first.status.success(),
        "first session failed: stdout={}\nstderr={}",
        stdout(&first),
        stderr(&first)
    );
    assert_eq!(
        stdout(&first).lines().collect::<Vec<_>>(),
        ["editmode = vi"]
    );

    let second = run_repl_piped_with_env(
        ":set editmode\n:set editmode emacs\n:quit\n",
        &[("FLICK_CONFIG_DIR", &cfg_dir)],
    );
    assert!(
        second.status.success(),
        "second session failed: stdout={}\nstderr={}",
        stdout(&second),
        stderr(&second)
    );
    assert_eq!(
        stdout(&second).lines().collect::<Vec<_>>(),
        ["editmode = vi", "editmode = emacs"]
    );

    let third =
        run_repl_piped_with_env(":set editmode\n:quit\n", &[("FLICK_CONFIG_DIR", &cfg_dir)]);
    assert!(third.status.success());
    assert_eq!(
        stdout(&third).lines().collect::<Vec<_>>(),
        ["editmode = emacs"]
    );

    let _ = fs::remove_dir_all(&cfg_dir);
}
