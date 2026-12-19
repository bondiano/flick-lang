//! `:watch` in a real `flick repl`: a pinned expression follows saves under
//! `--watch` with the value a fresh process gives, and a refused expression
//! runs nothing.

use std::fs;
use std::io::Write as _;
#[cfg(unix)]
use std::io::{BufRead as _, BufReader};
use std::path::Path;
use std::process::{Command, Output, Stdio};
#[cfg(unix)]
use std::time::Duration;
#[cfg(unix)]
use std::{env, thread};

use crate::common::project;

const MANIFEST: &str = concat!(
    "schema-version = 1\n\n[project]\nkind = \"lib\"\nsource-dir = \"src\"\n\n",
    "[dependencies]\nstd = \"",
    env!("CARGO_PKG_VERSION"),
    "\"\n"
);

const CALC: &str = "module App.Calc exposing (price)\n\nprice : Int -> Int\nlet price x = x * 2\n";
const CART: &str = "module App.Cart exposing (total, quote)\n\nimport App.Calc\n\ntotal : Int\nlet total = App.Calc.price 21\n\nquote : Int -> Int\nlet quote x = App.Calc.price x\n";

const NOISY: &str = "\
module App.Noisy exposing (loud, job)

import Host
import Console

shout : String ->{Host.Console} Unit
let shout s = Console.log (\"! \" ++ s)

loud : Int ->{Host.Console} Int
let loud n =
  shout \"side effect!\"
  n

job : Eff {Host.Console} {} Unit
let job = task { shout \"from a task\" }
";

fn piped(dir: &Path, input: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--color", "never"])
        .current_dir(dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(input.as_bytes())
        .expect("write phrases");
    child.wait_with_output().expect("flick repl exits")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn a_refused_watch_prints_nothing_of_its_expression() {
    let dir = project(
        "repl-watch-refused",
        &[("flick.toml", MANIFEST), ("src/App/Noisy.fl", NOISY)],
    );
    for (expr, effect) in [
        ("App.Noisy.loud 3", "side effect!"),
        ("App.Noisy.job", "from a task"),
    ] {
        let out = piped(&dir, &format!(":watch {expr}\n:watches\n"));
        let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
        assert_eq!(out.status.code(), Some(1), "stderr: {stderr}");
        assert_eq!(stdout, "", "a refusal pins and prints nothing");
        assert!(
            stderr.starts_with(&format!("cannot watch `{expr}`: ")) && !stderr.contains(effect),
            "{stderr}"
        );
    }
    // The same calls run as ordinary phrases, so the refusal is what kept them quiet.
    let out = piped(&dir, "App.Noisy.loud 3\n");
    assert_eq!(text(&out.stdout), "! side effect!\n3 : Int\n");
}

#[cfg(unix)]
#[test]
fn a_watch_refuses_a_foreign_c_call_the_live_session_makes() {
    let dir = project(
        "repl-watch-ffi",
        &[
            ("flick.toml", MANIFEST),
            (
                "src/App/Ffi.fl",
                "module App.Ffi exposing (label)\n\nadd : Int -> Int -> Int\nforeign pure add from \"./libwatch_add\" \"c_add_i32\"\n\nlabel : Int -> String\nlet label n = \"sum \" ++ show (add n 1)\n",
            ),
            ("add.c", "int c_add_i32(int a, int b) { return a + b; }\n"),
        ],
    );
    let lib = dir
        .join("src/App")
        .join(format!("libwatch_add.{}", env::consts::DLL_EXTENSION));
    let cc = Command::new(env::var("CC").unwrap_or_else(|_| "cc".to_owned()))
        .args(["-shared", "-fPIC"])
        .arg(dir.join("add.c"))
        .arg("-o")
        .arg(&lib)
        .output()
        .expect("invoke cc");
    assert!(cc.status.success(), "cc failed: {}", text(&cc.stderr));

    let out = piped(&dir, "App.Ffi.label 2\n:watch App.Ffi.label 2\n");
    assert_eq!(text(&out.stdout), "\"sum 3\" : String\n");
    assert_eq!(
        text(&out.stderr).trim_end(),
        "cannot watch `App.Ffi.label 2`: it reaches `App.Ffi.c_add_i32`, which needs \
         the `ffi` capability; a watch must be a pure value"
    );
}

#[cfg(unix)]
const PTY_DRIVER: &str = r##"
import fcntl, os, pty, re, select, struct, sys, termios, time

flick_bin, proj_dir, calc_path = sys.argv[1:4]
ansi_re = re.compile(r"\x1b(?:\[[0-?]*[ -/]*[@-~]|\][^\x07]*\x07|[@-Z\\-_])")

pid, master = pty.fork()
if pid == 0:
    os.environ["TERM"] = "xterm-256color"
    os.environ["FLICK_DATA_DIR"] = os.path.join(proj_dir, "data")
    os.environ["FLICK_CONFIG_DIR"] = os.path.join(proj_dir, "cfg")
    os.chdir(proj_dir)
    os.execv(flick_bin, [flick_bin, "repl", "--watch", "--color", "never"])

fcntl.ioctl(master, termios.TIOCSWINSZ, struct.pack("HHHH", 40, 160, 0, 0))
raw = []

def pump(timeout):
    end = time.monotonic() + timeout
    while time.monotonic() < end:
        r, _, _ = select.select([master], [], [], 0.05)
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
        raw.append(chunk)

def text():
    return ansi_re.sub("", b"".join(raw).decode("utf-8", errors="replace"))

def wait_for(needle, since, timeout=30.0):
    end = time.monotonic() + timeout
    while time.monotonic() < end:
        found = text().find(needle, since)
        if found >= 0:
            return found + len(needle)
        pump(0.05)
    raise AssertionError(f"timed out waiting for {needle!r}\n--- OUTPUT ---\n{text()}")

def send(line):
    os.write(master, (line + "\r").encode("utf-8"))

def save(body):
    time.sleep(0.2)
    with open(calc_path, "w", encoding="utf-8") as f:
        f.write(body)

pair = "(App.Cart.total, App.Cart.quote 21)"
mark = wait_for("flick>", 0)
send(":watch " + pair)
mark = wait_for(f"#1 {pair} = (42, 42) : (Int, Int) (rev 1)", mark)

save("module App.Calc exposing (price)\n\nprice : Int -> Int\nlet price x = x * 3\n")
mark = wait_for("[watch] reloaded App.Calc (rev 2, 1 definition hot-swapped)", mark)
mark = wait_for(f"#1 {pair} = (63, 63) : (Int, Int) (rev 2)", mark)
send(pair)
mark = wait_for("(42, 63) : (Int, Int)", mark)

save("module App.Calc exposing (price)\nlet price = (\n")
mark = wait_for("[watch] reload failed (kept previous version)", mark)
mark = wait_for(f"#1 {pair} = (63, 63) : (Int, Int) (rev 2; kept: save rejected)", mark)

send(":unwatch 1")
mark = wait_for("removed watch #1", mark)
send(":watches")
mark = wait_for("no watches", mark)
send(":quit")
pump(0.5)
_, status = os.waitpid(pid, 0)
assert os.waitstatus_to_exitcode(status) == 0, text()
"##;

#[cfg(unix)]
#[test]
fn pty_watch_follows_saves_and_keeps_its_value_over_a_rejected_one() {
    let dir = project(
        "repl-watch-pty",
        &[
            ("flick.toml", MANIFEST),
            ("src/App/Calc.fl", CALC),
            ("src/App/Cart.fl", CART),
        ],
    );
    let out = Command::new("python3")
        .arg("-c")
        .arg(PTY_DRIVER)
        .arg(env!("CARGO_BIN_EXE_flick"))
        .arg(&dir)
        .arg(dir.join("src/App/Calc.fl"))
        .output()
        .expect("run the python3 PTY driver");
    assert!(
        out.status.success(),
        "stdout={}\nstderr={}",
        text(&out.stdout),
        text(&out.stderr)
    );
}

#[cfg(unix)]
const SPIN: &str = "module App.Spin exposing (run)\n\nrounds : Int\nlet rounds = 10\n\ncount : Int -> Int -> Int\nlet rec count n acc = if n == 0 then acc else count (n - 1) (acc + 1)\n\nrun : Int -> Int\nlet run k = count (rounds + k) 0\n";

#[cfg(unix)]
#[test]
fn sigint_during_reload_cancels_the_refresh_and_keeps_the_session() {
    let dir = project(
        "repl-watch-sigint",
        &[
            (
                "flick.toml",
                "schema-version = 1\n\n[project]\nkind = \"lib\"\nsource-dir = \"src\"\n",
            ),
            ("src/App/Spin.fl", SPIN),
        ],
    );
    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--color", "never"])
        .current_dir(&dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl");
    let mut stdin = child.stdin.take().expect("stdin");
    let mut lines = BufReader::new(child.stdout.take().expect("stdout")).lines();
    writeln!(
        stdin,
        "let kept = 5\n:watch App.Spin.run 0\n:watch App.Spin.run 1"
    )
    .expect("write");
    stdin.flush().expect("flush");
    let pinned = "#2 App.Spin.run 1 = 11 : Int (rev 1)";
    let mut seen = Vec::new();
    while seen.last().map(String::as_str) != Some(pinned) {
        seen.push(
            lines
                .next()
                .expect("a line before the second watch")
                .expect("read"),
        );
    }

    fs::write(
        dir.join("src/App/Spin.fl"),
        SPIN.replace("= 10", "= 1000000000"),
    )
    .expect("save a slow revision");
    writeln!(stdin, ":reload").expect("write :reload");
    stdin.flush().expect("flush");
    // Early or late, the signal stops the refresh: one set during the
    // reload's check stops it before its first watch runs.
    thread::sleep(Duration::from_millis(300));
    let kill = Command::new("kill")
        .args(["-s", "INT", &child.id().to_string()])
        .status()
        .expect("send SIGINT");
    assert!(kill.success());
    writeln!(stdin, "kept + 1\n:watches\n:quit").expect("write");
    drop(stdin);
    let rest: Vec<String> = lines.map(|l| l.expect("read")).collect();
    let output = child.wait_with_output().expect("flick repl exits");
    let interrupted = [
        "#1 App.Spin.run 0 = 10 : Int (rev 1; rev 2 interrupted)",
        "#2 App.Spin.run 1 = 11 : Int (rev 1; rev 2 interrupted)",
    ];
    assert_eq!(
        rest[1..],
        [&interrupted[..], &["6 : Int"], &interrupted[..]].concat(),
        "stderr: {}",
        text(&output.stderr)
    );
    assert!(rest[0].starts_with("reloaded App.Spin (rev 2"), "{rest:?}");
    assert_eq!(output.status.code(), Some(0));
}

/// The lines `FLICK_REPL_WATCH_TRACE` appended, parsed.
fn trace_lines(path: &Path) -> Vec<serde_json::Value> {
    let text = fs::read_to_string(path).expect("the trace file");
    text.lines()
        .map(|line| serde_json::from_str(line).expect("one JSON object per line"))
        .collect()
}

#[test]
fn the_watch_trace_times_each_step_and_counts_what_the_session_keeps() {
    let dir = project(
        "repl-watch-trace",
        &[
            ("flick.toml", MANIFEST),
            ("src/App/Calc.fl", CALC),
            ("src/App/Cart.fl", CART),
        ],
    );
    let trace = dir.join("trace.jsonl");
    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl", "--color", "never"])
        .env("FLICK_REPL_WATCH_TRACE", &trace)
        .current_dir(&dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl");
    let input = ":watch App.Cart.quote 2\n:reload\n:reload!\n";
    let stdin = child.stdin.as_mut().expect("stdin");
    stdin.write_all(input.as_bytes()).expect("write phrases");
    let out = child.wait_with_output().expect("flick repl exits");
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stderr));

    let lines = trace_lines(&trace);
    let field = |line: &serde_json::Value, key: &str| line[key].clone();
    let phases: Vec<String> = lines
        .iter()
        .filter(|l| l["ev"] == "phase")
        .map(|l| field(l, "name").as_str().expect("a name").to_owned())
        .collect();
    let calculation = [
        "watch-check",
        "watch-lower",
        "watch-prepare",
        "watch-run",
        "watch-finish",
    ];
    // `:watch` calculates once; `:reload` finds nothing to check in; `:reload!`
    // rebuilds the session and carries the watch, whose sources did not change.
    let mut expected: Vec<&str> = calculation.to_vec();
    expected.extend(["check", "full-reload", "watch-plan"]);
    assert_eq!(phases, expected, "{lines:#?}");
    assert!(lines.iter().all(|l| l["t"].as_u64().is_some_and(|t| t > 0)));
    let run = lines
        .iter()
        .find(|l| l["name"] == "watch-run")
        .expect("a run");
    assert_eq!(run["tier"], "Reference");
    let check = lines
        .iter()
        .find(|l| l["name"] == "check")
        .expect("a check");
    assert_eq!(check["plan"], "unchanged");

    let decision = lines
        .iter()
        .find(|l| l["ev"] == "watch")
        .expect("a refresh");
    assert_eq!(
        (decision["id"].as_u64(), decision["refresh"].as_str()),
        (Some(1), Some("carry"))
    );
    let quiet = lines
        .iter()
        .find(|l| l["ev"] == "quiescent")
        .expect("a quiescent line");
    assert_eq!(quiet["watch_runs"], 1, "{quiet}");
    assert!(
        quiet["functions"].as_u64().is_some_and(|n| n > 0),
        "{quiet}"
    );
    for key in ["live_heap_slots", "live_heap_bytes", "retired_functions"] {
        assert!(quiet[key].is_u64(), "{key}: {quiet}");
    }
}
