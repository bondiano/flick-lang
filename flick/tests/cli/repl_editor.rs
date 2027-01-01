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

#[cfg(unix)]
#[test]
fn local_and_connected_terminals_show_signatures_and_reopen_failed_phrases() {
    // Exercise the line editor, including redraws between keystrokes, on a
    // real terminal. The RPC server is a separate, explicitly owned process.
    let driver = r#"
import fcntl, os, pty, re, select, signal, struct, subprocess, sys, tempfile, termios, time

binary = sys.argv[1]
ansi = re.compile(rb"\x1b(?:\[[0-?]*[ -/]*[@-~]|\][^\x07]*\x07|[78@-Z\\-_])")

def exercise(*args):
    with tempfile.TemporaryDirectory() as work:
        pid, master = pty.fork()
        if pid == 0:
            os.chdir(work)
            os.environ.update(TERM="xterm-256color", FLICK_DATA_DIR=work, FLICK_CONFIG_DIR=work)
            os.execv(binary, [binary, "repl", "--color", "never", *args])

        raw = bytearray()
        def pump():
            if not select.select([master], [], [], 0.1)[0]:
                return True
            try:
                chunk = os.read(master, 16384)
            except OSError:
                return False
            if not chunk:
                return False
            # Crossterm asks where the cursor is before painting the prompt.
            for _ in range((raw[-3:] + chunk).count(b"\x1b[6n")):
                os.write(master, b"\x1b[1;1R")
            raw.extend(chunk)
            return True

        def expect(needle, keys=b"", then=b""):
            start = len(raw)
            if keys:
                os.write(master, keys)
            deadline = time.monotonic() + 60
            while time.monotonic() < deadline and pump():
                text = ansi.sub(b"", raw[start:])
                if needle in text and then in text.partition(needle)[2]:
                    return
            raise AssertionError(f"{args} expected {needle!r} then {then!r}, saw {raw[-1500:]!r}")

        try:
            fcntl.ioctl(master, termios.TIOCSWINSZ, struct.pack("HHHH", 40, 160, 0, 0))
            expect(b"flick>")
            expect(b"vm \xc2\xb7", b"let join x n = x ++ show (n + 1)\r")
            expect(b"join : String -> [Int] -> String", b'join "a" ')
            expect(b'"a2" : String', b"1\r", b"flick>")
            expect(b'1 + "oops"', b'\x1b[200~let broken =\n1 + "oops"\n\x1b[201~')
            expect(b'..   1 + "oops"', b"\x1bq")
            expect(b"Alt-E at an empty prompt", b"\r", b"flick>")
            expect(b"let broken =", b"\x1be", b'1 + "oops"')
            expect(b'1 + z"oops"', b"z")
            expect(b"flick>", b"\x03")
            expect(b'"xy4" : String', b'join "xy" 3\r', b"flick>")
            os.write(master, b":quit\r")
            deadline = time.monotonic() + 10
            while time.monotonic() < deadline:
                if os.waitpid(pid, os.WNOHANG)[0]:
                    pid = None
                    return
                if not pump():
                    time.sleep(0.02)
            raise AssertionError(f"{args} did not exit after :quit: {raw[-800:]!r}")
        finally:
            os.close(master)
            if pid:
                os.kill(pid, signal.SIGKILL)
                os.waitpid(pid, 0)

exercise()
with tempfile.TemporaryDirectory(dir="/tmp") as work:
    sock = os.path.join(work, "session.sock")
    server = subprocess.Popen([binary, "repl", "--listen", sock], cwd=work, stdout=subprocess.PIPE)
    try:
        assert select.select([server.stdout], [], [], 60)[0], "no server ready message"
        assert server.stdout.readline(), "server exited during startup"
        exercise("--connect", sock)
    finally:
        server.terminate()
        try:
            server.wait(timeout=5)
        except subprocess.TimeoutExpired:
            server.kill()
            server.wait()
"#;
    let out = Command::new("python3")
        .args(["-c", driver, env!("CARGO_BIN_EXE_flick")])
        .output()
        .expect("run the python3 PTY driver");
    assert!(out.status.success(), "{}", stderr(&out));
}

/// Closes the terminal of a REPL that ignores `SIGHUP`, as under `nohup`.
#[cfg(unix)]
const LOST_TERMINAL: &str = r#"
import os, pty, signal, sys, time
pid, fd = pty.fork()
if pid == 0:
    signal.signal(signal.SIGHUP, signal.SIG_IGN)
    os.execv(sys.argv[1], [sys.argv[1], "repl", "--color", "never"])
seen = b""
while b"2 : Int" not in seen:
    seen += os.read(fd, 4096)
    if b"\x1b[6n" in seen:
        os.write(fd, b"\x1b[1;1R")
        seen = seen.replace(b"\x1b[6n", b"")
        os.write(fd, b"1 + 1\r")
time.sleep(0.5)
os.close(fd)
ends = time.monotonic() + 30
while time.monotonic() < ends:
    done, status = os.waitpid(pid, os.WNOHANG)
    if done:
        sys.exit(os.waitstatus_to_exitcode(status))
    time.sleep(0.05)
os.kill(pid, signal.SIGKILL)
os.waitpid(pid, 0)
sys.exit("the REPL is still there without its terminal")
"#;

#[cfg(unix)]
#[test]
fn a_lost_terminal_ends_the_repl() {
    let out = Command::new("python3")
        .args(["-c", LOST_TERMINAL, env!("CARGO_BIN_EXE_flick")])
        .current_dir(temp_dir("lost-terminal"))
        .stdin(Stdio::null())
        .output()
        .expect("run the python3 PTY driver");
    assert!(out.status.success(), "{}{}", stdout(&out), stderr(&out));
}
