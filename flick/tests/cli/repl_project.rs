//! CLI integration tests for `#1011`: startup project loading (`examples/mtl`),
//! `--project`, `:load`, `:module`, and `:reload`.

use std::env;
use std::fs;
use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::{self, Child, ChildStdin, ChildStdout, Command, ExitStatus, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{SystemTime, UNIX_EPOCH};

#[cfg(feature = "vm")]
mod runtime;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempProject {
    dir: PathBuf,
}

impl TempProject {
    fn new(tag: &str) -> Self {
        let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let unique = format!(
            "flick-cli-repl-proj-{tag}-{}-{}-{seq}",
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
        Self { dir }
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let path = self.dir.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create parent dir");
        }
        fs::write(&path, content).expect("write project file");
        path
    }
}

impl Drop for TempProject {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

struct LiveReplProcess {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    stderr_buf: Arc<Mutex<String>>,
    stderr_thread: Option<thread::JoinHandle<()>>,
}

impl LiveReplProcess {
    fn spawn(project_dir: &Path, extra_args: &[&str]) -> Self {
        let project_arg = project_dir.to_string_lossy().into_owned();
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_flick"));
        cmd.args(["--project", &project_arg, "repl"])
            .args(extra_args)
            .current_dir(repo_root())
            .env("PATH", "")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = cmd.spawn().expect("spawn live flick repl");
        let stdin = child.stdin.take().expect("piped stdin");
        let stdout = BufReader::new(child.stdout.take().expect("piped stdout"));
        let mut stderr = child.stderr.take().expect("piped stderr");
        let stderr_buf = Arc::new(Mutex::new(String::new()));
        let sink = Arc::clone(&stderr_buf);
        let stderr_thread = thread::spawn(move || {
            let mut buf = [0u8; 512];
            while let Ok(n) = stderr.read(&mut buf) {
                if n == 0 {
                    break;
                }
                if let Ok(mut guard) = sink.lock() {
                    guard.push_str(&String::from_utf8_lossy(&buf[..n]));
                }
            }
        });
        Self {
            child,
            stdin,
            stdout,
            stderr_buf,
            stderr_thread: Some(stderr_thread),
        }
    }

    fn send(&mut self, line: &str) {
        writeln!(self.stdin, "{line}").expect("write stdin line");
        self.stdin.flush().expect("flush stdin");
    }

    fn read_stdout_line(&mut self) -> String {
        let mut line = String::new();
        let n = self.stdout.read_line(&mut line).expect("read stdout line");
        assert!(
            n > 0,
            "unexpected EOF from flick repl stdout; stderr={}",
            self.stderr_snapshot()
        );
        line.trim_end_matches(['\r', '\n']).to_owned()
    }

    fn stderr_snapshot(&self) -> String {
        self.stderr_buf.lock().expect("lock stderr").clone()
    }

    fn quit(mut self) -> (ExitStatus, String) {
        let _ = writeln!(self.stdin, ":quit");
        let _ = self.stdin.flush();
        drop(self.stdin);
        let status = self.child.wait().expect("wait flick repl");
        if let Some(handle) = self.stderr_thread.take() {
            let _ = handle.join();
        }
        let stderr = self.stderr_buf.lock().expect("lock stderr").clone();
        (status, stderr)
    }
}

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

#[test]
fn two_module_fixture_shows_initial_live_reload_and_fresh_oracle_results() {
    let proj = TempProject::new("1524-two-module");
    proj.write(
        "src/App/Calc.fl",
        "\
module App.Calc exposing (price)

price : Int -> Int
let price x = x * 2
",
    );
    proj.write(
        "src/App/Cart.fl",
        "\
module App.Cart exposing (total, quote)

import App.Calc

total : Int
let total = App.Calc.price 21

quote : Int -> Int
let quote x = App.Calc.price x
",
    );

    // 1. Initial live session (rev 1): (total, quote 21) == (42, 42).
    let mut live = LiveReplProcess::spawn(&proj.dir, &[]);
    live.send("(App.Cart.total, App.Cart.quote 21)");
    assert_eq!(live.read_stdout_line(), "(42, 42) : (Int, Int)");

    // 2. Edit multiplier to 3 and issue :reload in the same live session -> rev 2, (42, 63).
    proj.write(
        "src/App/Calc.fl",
        "\
module App.Calc exposing (price)

price : Int -> Int
let price x = x * 3
",
    );
    live.send(":reload");
    let reload_line = live.read_stdout_line();
    assert_eq!(
        reload_line,
        "reloaded App.Calc (rev 2, 1 definition hot-swapped)"
    );

    live.send("(App.Cart.total, App.Cart.quote 21)");
    assert_eq!(live.read_stdout_line(), "(42, 63) : (Int, Int)");

    // Unchanged save reports no changes and does not bump revision.
    proj.write(
        "src/App/Calc.fl",
        "\
module App.Calc exposing (price)

price : Int -> Int
let price x = x * 3
",
    );
    live.send(":reload");
    assert_eq!(live.read_stdout_line(), "no changes to reload");

    // Next real edit advances cleanly to rev 3 (proving unchanged save did not bump rev).
    proj.write(
        "src/App/Calc.fl",
        "\
module App.Calc exposing (price)

price : Int -> Int
let price x = x * 3 + 0
",
    );
    live.send(":reload");
    let reload_v3 = live.read_stdout_line();
    assert!(
        reload_v3.contains("reloaded App.Calc (rev 3,"),
        "expected rev 3 after unchanged save, got: {reload_v3}"
    );

    let (status, stderr) = live.quit();
    assert!(
        status.success(),
        "live repl failed: status={status:?}\nstderr={stderr}"
    );
    assert!(stderr.is_empty(), "unexpected stderr:\n{stderr}");

    // 3. Fresh process against the edited files -> (63, 63).
    proj.write(
        "src/App/Calc.fl",
        "\
module App.Calc exposing (price)

price : Int -> Int
let price x = x * 3
",
    );
    let fresh = run_repl_in(
        &proj.dir,
        &["--eval", "(App.Cart.total, App.Cart.quote 21)"],
        None,
    );
    let fresh_stdout = String::from_utf8_lossy(&fresh.stdout);
    let fresh_stderr = String::from_utf8_lossy(&fresh.stderr);
    assert!(
        fresh.status.success(),
        "fresh repl failed: status={:?}\nstdout={fresh_stdout}\nstderr={fresh_stderr}",
        fresh.status
    );
    assert!(
        fresh_stderr.is_empty(),
        "unexpected fresh stderr:\n{fresh_stderr}"
    );
    assert_eq!(fresh_stdout.trim(), "(63, 63) : (Int, Int)");
}

#[test]
fn mixed_edit_with_failing_new_initializer_keeps_previous_revision_and_state_in_cli() {
    let proj = TempProject::new("mixed-edit-cli");
    proj.write(
        "src/App/Calc.fl",
        "\
module App.Calc exposing (price)

price : Int -> Int
let price x = x * 2
",
    );

    let mut live = LiveReplProcess::spawn(&proj.dir, &["--keep-going"]);
    live.send("App.Calc.price 10");
    assert_eq!(live.read_stdout_line(), "20 : Int");

    // In one edit, change `price` AND add a failing new initializer `boom`.
    proj.write(
        "src/App/Calc.fl",
        "\
module App.Calc exposing (price, boom)

price : Int -> Int
let price x = x * 5

boom : Int
let boom = todo \"boom\"
",
    );
    live.send(":reload");
    // Existing function must STILL return 20 (rolled back) and `:t App.Calc.boom` must fail.
    live.send("App.Calc.price 10");
    assert_eq!(
        live.read_stdout_line(),
        "20 : Int",
        "mixed edit with failing initializer must roll back App.Calc.price; stderr={}",
        live.stderr_snapshot()
    );
    live.send(":t App.Calc.boom");
    // Repair the file and retry reload -> revision advances from 1 to 2.
    proj.write(
        "src/App/Calc.fl",
        "\
module App.Calc exposing (price, bonus)

price : Int -> Int
let price x = x * 5

bonus : Int
let bonus = price 3
",
    );
    live.send(":reload");
    assert_eq!(
        live.read_stdout_line(),
        "reloaded App.Calc (rev 2, 2 definitions hot-swapped)"
    );
    live.send("(App.Calc.price 10, App.Calc.bonus)");
    assert_eq!(live.read_stdout_line(), "(50, 15) : (Int, Int)");

    let (_status, stderr) = live.quit();
    assert!(
        stderr.contains("App.Calc.boom") && stderr.contains("rolled back"),
        "expected rollback diagnostic on stderr, got:\n{stderr}"
    );
    assert!(
        stderr.contains("boom"),
        "expected unknown binding error for `:t App.Calc.boom` on stderr:\n{stderr}"
    );
}

#[cfg(unix)]
const PTY_WATCH_DRIVER: &str = r#"
import fcntl, os, pty, re, select, struct, sys, termios, time

flick_bin, proj_dir, calc_path, data_dir, cfg_dir = sys.argv[1:6]
ansi_re = re.compile(r"\x1b(?:\[[0-?]*[ -/]*[@-~]|\][^\x07]*\x07|[@-Z\\-_])")

pid, master = pty.fork()
if pid == 0:
    os.environ["TERM"] = "xterm-256color"
    os.environ["FLICK_DATA_DIR"] = data_dir
    os.environ["FLICK_CONFIG_DIR"] = cfg_dir
    os.chdir(proj_dir)
    os.execv(
        flick_bin,
        [flick_bin, "--project", proj_dir, "repl", "--watch", "--color", "never"],
    )

fcntl.ioctl(master, termios.TIOCSWINSZ, struct.pack("HHHH", 40, 120, 0, 0))

raw_chunks = []

def pump(timeout):
    end = time.monotonic() + timeout
    while time.monotonic() < end:
        rem = max(0.01, min(0.05, end - time.monotonic()))
        r, _, _ = select.select([master], [], [], rem)
        if not r:
            continue
        try:
            chunk = os.read(master, 4096)
        except OSError:
            break
        if not chunk:
            break
        if b"\x1b[6n" in chunk:
            os.write(master, b"\x1b[1;1R")
        raw_chunks.append(chunk)

def clean_text():
    return ansi_re.sub("", b"".join(raw_chunks).decode("utf-8", errors="replace"))

def wait_for(needle, since_idx, timeout=15.0):
    end = time.monotonic() + timeout
    while time.monotonic() < end:
        text = clean_text()
        if needle in text[since_idx:]:
            return text
        pump(0.05)
    raise AssertionError(f"timed out waiting for {needle!r} after offset {since_idx}\n--- OUTPUT ---\n{clean_text()}")

def send_line(line):
    os.write(master, (line + "\r").encode("utf-8"))

# 1. Wait for startup project load notice (rev 1) and interactive prompt.
text = wait_for("loaded 1 project module(s) (rev 1): App.Calc", 0, timeout=20.0)
text = wait_for("flick>", 0, timeout=20.0)

# Evaluate initial function at rev 1.
mark = len(text)
send_line("App.Calc.price 10")
text = wait_for("20 : Int", mark)

# 2. Unchanged save (rewrite identical bytes, touching mtime) -> ZERO [watch] output.
mark_unchanged = len(text)
with open(calc_path, "r", encoding="utf-8") as f:
    original = f.read()
time.sleep(0.15)
with open(calc_path, "w", encoding="utf-8") as f:
    f.write(original)
pump(0.5)
after_unchanged = clean_text()[mark_unchanged:]
assert "[watch]" not in after_unchanged, f"unchanged save emitted watch output: {after_unchanged!r}"

# 3. Incompatible signature change -> watch notifies and previous rev 1 stays usable.
mark_incompat = len(clean_text())
with open(calc_path, "w", encoding="utf-8") as f:
    f.write("module App.Calc exposing (price)\n\nprice : String -> Int\nlet price _ = 0\n")
text = wait_for("[watch] cannot hot-swap incompatible change(s): App.Calc.price", mark_incompat)
mark = len(text)
send_line("App.Calc.price 10")
text = wait_for("20 : Int", mark)

# 4. Compile error -> watch notifies and previous rev 1 stays usable.
mark_err = len(text)
with open(calc_path, "w", encoding="utf-8") as f:
    f.write("module App.Calc exposing (price)\nlet price = (\n")
text = wait_for("[watch] reload failed (kept previous version)", mark_err)
mark = len(text)
send_line("App.Calc.price 10")
text = wait_for("20 : Int", mark)

# 5. Repair -> watch hot-swaps and publishes rev 2!
mark_repair = len(text)
with open(calc_path, "w", encoding="utf-8") as f:
    f.write("module App.Calc exposing (price)\n\nprice : Int -> Int\nlet price x = x * 5\n")
text = wait_for("[watch] reloaded App.Calc (rev 2, 1 definition hot-swapped)", mark_repair)
mark = len(text)
send_line("App.Calc.price 10")
text = wait_for("50 : Int", mark)

# 6. Clean quit with zero VM leaks.
send_line(":quit")
pump(0.5)
_, wait_status = os.waitpid(pid, 0)
os.close(master)
exit_code = os.waitstatus_to_exitcode(wait_status)
assert exit_code == 0, f"flick repl --watch exited with {exit_code}\n--- OUTPUT ---\n{clean_text()}"
"#;

#[cfg(unix)]
#[test]
fn pty_watch_handles_unchanged_save_incompatible_compile_error_repair_and_retry() {
    let proj = TempProject::new("pty-watch");
    let calc_v1 = "module App.Calc exposing (price)\n\nprice : Int -> Int\nlet price x = x * 2\n";
    let calc_path = proj.write("src/App/Calc.fl", calc_v1);
    let data_dir = proj.dir.join("data");
    let cfg_dir = proj.dir.join("cfg");
    fs::create_dir_all(&data_dir).expect("create data dir");
    fs::create_dir_all(&cfg_dir).expect("create cfg dir");

    let out = Command::new("python3")
        .arg("-c")
        .arg(PTY_WATCH_DRIVER)
        .arg(env!("CARGO_BIN_EXE_flick"))
        .arg(&proj.dir)
        .arg(&calc_path)
        .arg(&data_dir)
        .arg(&cfg_dir)
        .output()
        .expect("run python3 PTY driver for flick repl --watch");

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "PTY --watch test failed: status={:?}\nstdout={stdout}\nstderr={stderr}",
        out.status
    );
}

#[test]
fn repl_cli_relative_load_uses_explicit_project_and_invalid_manifest_fails_eval() {
    let proj = TempProject::new("rel-load-cli");
    proj.write(
        "Extra.fl",
        "module Extra exposing (quad)\n\nquad : Int -> Int\nlet quad x = x * 4\n",
    );
    let project_arg = proj.dir.to_string_lossy().into_owned();
    let out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args([
            "--project",
            &project_arg,
            "repl",
            "--eval",
            ":load Extra.fl",
            "--eval",
            "quad 3",
        ])
        .current_dir(env::temp_dir())
        .env("PATH", "")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .expect("run flick --project repl relative :load");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "relative :load failed: status={:?}\nstdout={stdout}\nstderr={stderr}",
        out.status
    );
    assert!(stderr.is_empty(), "unexpected stderr:\n{stderr}");
    assert!(stdout.contains("12 : Int"), "stdout:\n{stdout}");

    // Invalid flick.toml with explicit `--project` must report diagnostic and exit non-zero.
    let bad = TempProject::new("bad-manifest-cli");
    fs::write(bad.dir.join("flick.toml"), "[broken toml").expect("write invalid flick.toml");
    let bad_arg = bad.dir.to_string_lossy().into_owned();
    let bad_out = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["--project", &bad_arg, "repl", "--eval", "1 + 1"])
        .current_dir(env::temp_dir())
        .env("PATH", "")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .expect("run flick --project bad repl --eval");
    let bad_stderr = String::from_utf8_lossy(&bad_out.stderr);
    assert!(
        !bad_out.status.success(),
        "expected non-zero exit for invalid --project flick.toml, stdout={}",
        String::from_utf8_lossy(&bad_out.stdout)
    );
    assert!(
        bad_stderr.contains("FLICK-P00") && bad_stderr.contains("flick.toml"),
        "expected manifest diagnostic on stderr, got:\n{bad_stderr}"
    );
}
