//! CLI integration tests for `flick repl` on the live in-process VM (`#999`).
//!
//! Covers all six acceptance criteria without requiring a TTY:
//! 1. Persistent bindings (`let n = 41` then `n + 1` -> `42 : Int`).
//! 2. Host effects under `Host.live` (`Platform.stdout_line "hi"` -> `hi` + `() : Unit`).
//! 3. Unhandled user effect reports its name + `:handle` hint; after `:handle`, it runs.
//! 4. Auto-await of tasks (`task { 7 }` -> `7 : Int`) and typed failure without crashing.
//! 5. Ctrl-C / `SIGINT` interrupting an infinite loop inside a scope with a finalizer
//!    runs its finalizer once, returns to the prompt, and preserves earlier bindings.
//! 6. `:bg` on a looping task returns immediately, `:jobs` lists it, and `:kill 1`
//!    stops it with scope finalization.

use std::io::{BufRead, BufReader, Write as _};
use std::path::Path;
use std::process::{Command, Output, Stdio};
use std::thread;
use std::time::Duration;

pub(super) fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

pub(super) fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

pub(super) fn run_repl_piped(input: &str) -> Output {
    run_repl_piped_args(&[], input)
}

pub(super) fn run_repl_piped_args(args: &[&str], input: &str) -> Output {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .arg("repl")
        .args(args)
        .current_dir(&repo)
        .env("PATH", "")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl");
    {
        let mut stdin = child.stdin.take().expect("piped stdin");
        stdin
            .write_all(input.as_bytes())
            .expect("write repl script");
    }
    child.wait_with_output().expect("wait flick repl")
}

#[test]
fn repl_persistent_bindings_and_host_effects() {
    let script = "\
import Platform
let n = 41
n + 1
Platform.stdout_line \"hi\"
:quit
";
    let out = run_repl_piped(script);
    assert!(
        out.status.success(),
        "repl failed: status={:?}\nstdout={}\nstderr={}",
        out.status,
        stdout(&out),
        stderr(&out)
    );
    let out_text = stdout(&out);
    let lines: Vec<&str> = out_text.lines().collect();
    assert_eq!(lines, ["42 : Int", "hi", "() : Unit"]);
}

#[test]
fn repl_unhandled_effect_reports_hint_and_runs_after_handle_and_provide() {
    let script = "\
effect Ask =
  ask : Unit ->{} Int

Ask.ask ()
:handle (try _ () with | Ask.ask () -> 42)
Ask.ask ()
service Cfg =
  port : Unit ->{} Int

:provide Layer.succeed Cfg { port = fun () -> 8080 }
Cfg.port ()
:quit
";
    let out = run_repl_piped_args(&["--keep-going"], script);
    assert_eq!(
        out.status.code(),
        Some(1),
        "expected exit 1 after unhandled effect under --keep-going: status={:?}\nstdout={}\nstderr={}",
        out.status,
        stdout(&out),
        stderr(&out)
    );
    let err = stderr(&out);
    assert!(
        err.contains("Ask") && err.contains(":handle"),
        "expected unhandled effect name and :handle hint in stderr, got:\n{err}"
    );
    let out_text = stdout(&out);
    assert!(
        out_text.contains("42 : Int"),
        "expected handled `Ask.ask ()` to print `42 : Int`, got:\n{out_text}"
    );
    assert!(
        out_text.contains("8080 : Int"),
        "expected provided `Cfg.port ()` to print `8080 : Int`, got stdout:\n{out_text}\nstderr:\n{err}"
    );
}

#[test]
fn repl_unhandled_service_suggests_provide_not_handle() {
    let script = "\
service Clock =
  now : Unit ->{} Int

Clock.now ()
:quit
";
    let out = run_repl_piped_args(&["--keep-going"], script);
    assert_eq!(
        out.status.code(),
        Some(1),
        "expected exit 1 after unhandled service under --keep-going: status={:?}\nstdout={}\nstderr={}",
        out.status,
        stdout(&out),
        stderr(&out)
    );
    let err = stderr(&out);
    assert!(
        err.contains("Clock") && err.contains(":provide"),
        "expected unhandled service hint mentioning `Clock` and `:provide`, got:\n{err}"
    );
    assert!(
        !err.contains(":handle"),
        "unhandled service hint must not suggest `:handle`, got:\n{err}"
    );
}

#[test]
fn repl_cold_declaration_compilation_does_not_count_against_timeout() {
    let out = run_repl_piped_args(
        &[
            "--keep-going",
            "--eval",
            ":set timeout 100ms",
            "--eval",
            "spin : Int -> Int\nlet rec spin n = spin (n + 1)",
            "--eval",
            "spin 0",
            "--eval",
            "1 + 2",
        ],
        "",
    );
    assert_eq!(
        out.status.code(),
        Some(1),
        "expected exit 1 from `spin 0` timeout under --keep-going: status={:?}\nstdout={}\nstderr={}",
        out.status,
        stdout(&out),
        stderr(&out)
    );
    let err = stderr(&out);
    let out_text = stdout(&out);
    assert_eq!(
        err.matches("timed out after 100ms").count(),
        1,
        "expected exactly one timeout (for `spin 0`, not `let rec spin`), got stderr:\n{err}\nstdout:\n{out_text}"
    );
    assert!(
        !err.contains("FLICK-T001"),
        "`let rec spin` must have succeeded before `spin 0`, got stderr:\n{err}"
    );
    assert!(
        out_text.contains("3 : Int"),
        "expected `1 + 2` to evaluate after timeout, got stdout:\n{out_text}"
    );
}

#[test]
fn repl_paused_frame_eval_maps_errors_to_user_input_without_wrapper_or_r013_leak() {
    let out = run_repl_piped_args(
        &[
            "--keep-going",
            "--eval",
            "let f x = x + 10",
            "--eval",
            ":break f",
            "--eval",
            "f 5",
            "--eval",
            "let z_in_frame = 99",
            "--eval",
            r#"1 + "a""#,
            "--eval",
            "x + 1",
            "--eval",
            ":continue",
        ],
        "",
    );
    let err = stderr(&out);
    let out_text = stdout(&out);
    assert!(
        err.contains("cannot evaluate declarations while paused at a breakpoint"),
        "expected declaration refusal while paused, got stderr:\n{err}"
    );
    assert!(
        err.contains("FLICK-T003"),
        "expected FLICK-T003 type error for `1 + \"a\"` while paused, got stderr:\n{err}"
    );
    assert!(
        !err.contains("fun (") && !err.contains("Repl/View.fl"),
        "synthetic frame wrapper must not leak into CLI diagnostics:\n{err}"
    );
    assert!(
        !err.contains("FLICK-R013") && !err.contains("FLICK-R012"),
        "synthetic unused binder/import warnings must be dropped:\n{err}"
    );
    assert!(
        out_text.contains("6 : Int") && out_text.contains("15 : Int"),
        "expected paused frame eval `6 : Int` and `:continue` result `15 : Int`, got:\n{out_text}"
    );
}

#[test]
fn repl_auto_awaits_tasks_and_continues_after_typed_error() {
    let script = "\
type error Boom = Boom String
task { 7 }
task { Fail.fail (Boom \"oops\") }
10 + 20
:quit
";
    let out = run_repl_piped_args(&["--keep-going"], script);
    assert_eq!(
        out.status.code(),
        Some(1),
        "expected exit 1 after unhandled effect under --keep-going: status={:?}\nstdout={}\nstderr={}",
        out.status,
        stdout(&out),
        stderr(&out)
    );
    let out_text = stdout(&out);
    let err_text = stderr(&out);
    assert!(
        out_text.contains("7 : Int"),
        "expected `task {{ 7 }}` to print `7 : Int`, got:\n{out_text}"
    );
    assert!(
        err_text.contains("Boom") && err_text.contains("oops"),
        "expected typed error in stderr, got:\n{err_text}"
    );
    assert!(
        out_text.contains("30 : Int"),
        "expected session to continue after typed error, got:\n{out_text}"
    );
}

#[cfg(unix)]
#[test]
fn repl_sigint_interrupts_infinite_loop_runs_finalizer_once_and_keeps_bindings() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl"])
        .current_dir(&repo)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl");

    let pid = child.id();
    let mut stdin = child.stdin.take().expect("piped stdin");
    let child_stdout = child.stdout.take().expect("piped stdout");
    let mut reader = BufReader::new(child_stdout);

    // 1. Bind `n = 41` and warm up `Scope` + `Platform` in the VM cache.
    writeln!(stdin, "import Platform").expect("write import");
    writeln!(stdin, "let n = 41").expect("write binding");
    writeln!(stdin, "let say = Platform.stdout_line").expect("write Platform warmup");
    writeln!(stdin, "scope {{ Scope.add_finalizer (task {{ () }}); 1 }}").expect("write warmup");
    stdin.flush().expect("flush warmup");

    let mut line = String::new();
    reader.read_line(&mut line).expect("read warmup result");
    assert_eq!(line.trim(), "1 : Int");

    // 2. Start an infinite loop inside a scope with a finalizer.
    writeln!(
        stdin,
        "scope {{\n  Scope.add_finalizer (task {{ Platform.stdout_line \"finalizer ran\" }})\n  loop {{ () }}\n}}"
    )
    .expect("write infinite loop");
    stdin.flush().expect("flush infinite loop");

    // Give the already-warm VM plenty of time to enter the scope and spin in `loop`.
    thread::sleep(Duration::from_millis(250));
    assert!(
        child.try_wait().expect("try_wait").is_none(),
        "repl exited unexpectedly before SIGINT"
    );

    // 3. Deliver real OS SIGINT (no TTY).
    let status = Command::new("kill")
        .args(["-s", "INT", &pid.to_string()])
        .status()
        .expect("send SIGINT");
    assert!(status.success(), "kill -s INT failed");

    // 4. Finalizer runs once and control returns to the prompt.
    line.clear();
    reader.read_line(&mut line).expect("read finalizer output");
    assert_eq!(line.trim(), "finalizer ran");

    // 5. Earlier binding `n = 41` is still usable!
    writeln!(stdin, "n + 1").expect("write post-interrupt expression");
    writeln!(stdin, ":quit").expect("write quit");
    stdin.flush().expect("flush post-interrupt");
    drop(stdin);

    let mut rest = Vec::new();
    for entry in reader.lines() {
        rest.push(entry.expect("read remaining stdout line"));
    }
    assert_eq!(rest, ["42 : Int"]);

    let output = child.wait_with_output().expect("wait repl exit");
    assert!(
        output.status.success(),
        "repl exited unsuccessfully after SIGINT: {:?}\nstderr={}",
        output.status,
        stderr(&output)
    );
    let err = stderr(&output);
    assert!(
        err.contains("interrupted"),
        "expected `interrupted` notice on stderr, got:\n{err}"
    );
}

#[test]
fn repl_bg_jobs_and_kill_finalize_cleanly() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(["repl"])
        .current_dir(&repo)
        .env("PATH", "")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn flick repl");

    let mut stdin = child.stdin.take().expect("piped stdin");
    let child_stdout = child.stdout.take().expect("piped stdout");
    let mut reader = BufReader::new(child_stdout);

    writeln!(stdin, "import Platform").expect("write import");
    // Start a looping background task with a scope finalizer; returns immediately.
    writeln!(
        stdin,
        ":bg task {{\n  scope {{\n    Scope.add_finalizer (task {{ Platform.stdout_line \"bg finalized\" }})\n    loop {{ () }}\n  }}\n}}"
    )
    .expect("write :bg");
    stdin.flush().expect("flush :bg");

    let mut line = String::new();
    reader.read_line(&mut line).expect("read :bg started");
    assert_eq!(line.trim(), "[1] started");

    // List active background jobs.
    writeln!(stdin, ":jobs").expect("write :jobs");
    stdin.flush().expect("flush :jobs");
    line.clear();
    reader.read_line(&mut line).expect("read :jobs output");
    assert!(
        line.contains("[1]") && line.contains("running"),
        "expected running job 1 in :jobs output, got: {line:?}"
    );

    // Give the background thread a moment to enter the scope, then kill it.
    thread::sleep(Duration::from_millis(50));
    writeln!(stdin, ":kill 1").expect("write :kill 1");
    writeln!(stdin, ":quit").expect("write :quit");
    stdin.flush().expect("flush :kill and :quit");
    drop(stdin);

    let mut remaining = Vec::new();
    for entry in reader.lines() {
        remaining.push(entry.expect("read remaining lines"));
    }
    assert_eq!(
        remaining,
        ["bg finalized", "[1] killed"],
        "expected finalizer output followed by killed status"
    );

    let output = child.wait_with_output().expect("wait repl exit");
    assert!(
        output.status.success(),
        "repl failed after :kill: {:?}\nstderr={}",
        output.status,
        stderr(&output)
    );
}

#[test]
fn repl_let_bang_evaluates_once_awaits_tasks_binds_patterns_rolls_back_and_shadows() {
    let script = "\
import Platform
effect Tick =
  next : Unit ->{} Int

let! missing = Tick.next ()
missing
:handle (try _ () with | Tick.next () -> await (task { Platform.stdout_line \"tick once\"; 7 }))
let! first = Tick.next ()
first
first
let! answer = task { 6 * 7 }
answer
let! (a, b) = task { Platform.stdout_line \"pair once\"; (10, 32) }
a
b
a + b
let! { x; y } = task { { x = 3; y = 4 } }
x + y
type error Boom = Boom String
let! failed = task { Fail.fail (Boom \"nope\") }
failed
let f () = answer
let! answer = task { answer + 8 }
answer
let answer = 1
answer
f ()
let! () = Platform.stdout_line \"done\"
:quit
";
    let out = run_repl_piped_args(&["--keep-going"], script);
    assert_eq!(
        out.status.code(),
        Some(1),
        "expected exit 1 after unhandled effect under --keep-going: status={:?}\nstdout={}\nstderr={}",
        out.status,
        stdout(&out),
        stderr(&out)
    );
    let out_text = stdout(&out);
    let err_text = stderr(&out);

    // Unhandled effect rolled back `missing` cleanly.
    assert!(
        err_text.contains("Tick") && err_text.contains(":handle"),
        "expected unhandled effect hint for `Tick`, got stderr:\n{err_text}"
    );
    assert!(
        err_text.contains("FLICK-T001") && err_text.contains("missing"),
        "expected unbound `missing` after unhandled effect rollback, got stderr:\n{err_text}"
    );

    // Typed failure printed its error and rolled back `failed` so referencing it failed with T001.
    assert!(
        err_text.contains("Boom") && err_text.contains("nope"),
        "expected typed error for failed let!, got stderr:\n{err_text}"
    );
    assert!(
        err_text.contains("FLICK-T001") && err_text.contains("failed"),
        "expected unbound `failed` after rollback, got stderr:\n{err_text}"
    );

    // Effectful RHS evaluated strictly once even though bound variables are read repeatedly.
    assert_eq!(
        out_text.matches("tick once").count(),
        1,
        "expected `tick once` exactly once, got stdout:\n{out_text}"
    );
    assert_eq!(
        out_text.matches("pair once").count(),
        1,
        "expected `pair once` exactly once, got stdout:\n{out_text}"
    );

    let lines: Vec<&str> = out_text.lines().collect();
    assert_eq!(
        lines,
        [
            "handling Tick",
            "tick once",
            "7 : Int",
            "7 : Int",
            "42 : Int",
            "pair once",
            "10 : Int",
            "32 : Int",
            "42 : Int",
            "7 : Int",
            "50 : Int",
            "1 : Int",
            "42 : Int",
            "done",
        ],
        "unexpected repl stdout:\n{out_text}\nstderr:\n{err_text}"
    );
}

#[test]
fn repl_prints_typed_values_show_overrides_opaque_types_truncation_and_cycles() {
    let script = "\
[1, 2, 3]
{ name = \"a\"; age = 3 }
Some (Ok 1)
identity
type Secret = Secret String
instance Show Secret =
  let show _ = \"<redacted>\"

Secret \"hunter2\"
type Box a = Box a
instance Show a => Show (Box a) =
  let show (Box x) = \"Box<\" ++ show x ++ \">\"

Box 42
Box identity
type Point = Point Int Int deriving Show
Point 3 4
show (Point 3 4)
import OrderedMap
OrderedMap.empty
[OrderedMap.empty]
List.range 0 10000
import Ref
type Node = Node (Ref (Option Node))
let! r = Ref.make (None : Option Node)
let! () = Ref.set r (Some (Node r))
r
:quit
";
    let out = run_repl_piped(script);
    assert!(
        out.status.success(),
        "repl failed: status={:?}\nstdout={}\nstderr={}",
        out.status,
        stdout(&out),
        stderr(&out)
    );
    let out_text = stdout(&out);
    let err_text = stderr(&out);
    assert!(
        err_text.is_empty(),
        "unexpected repl stderr:\n{err_text}\nstdout:\n{out_text}"
    );
    // Piped stdout is non-TTY: must contain zero ANSI escape codes.
    assert!(
        !out_text.contains('\x1b'),
        "non-TTY output contained ANSI escapes:\n{out_text:?}"
    );

    assert!(
        out_text.contains("[1, 2, 3] : List Int"),
        "missing list output:\n{out_text}"
    );
    assert!(
        out_text.contains("{ name = \"a\", age = 3 } : ")
            || out_text.contains("{ age = 3, name = \"a\" } : "),
        "missing record output:\n{out_text}"
    );
    assert!(
        out_text.contains("Some (Ok 1) : forall (linear a). (Option (Result a Int))^{none}"),
        "missing nested constructor output:\n{out_text}"
    );
    assert!(
        out_text.contains("<function> : a -> a"),
        "missing function output:\n{out_text}"
    );
    assert!(
        out_text.contains("<redacted> : Secret"),
        "explicit handwritten Show should override structural output:\n{out_text}"
    );
    assert!(
        out_text.contains("Box<42> : (Box Int)^{none}"),
        "parameterized explicit Show should run when inner Show resolves:\n{out_text}"
    );
    assert!(
        out_text.contains("Box <function> : "),
        "parameterized explicit Show should fall back to structural when inner Show is absent:\n{out_text}"
    );
    assert!(
        out_text.contains("Point 3 4 : Point"),
        "deriving Show should use structural output:\n{out_text}"
    );
    assert!(
        out_text.contains("<OrderedMap> : OrderedMap a b"),
        "opaque std type should print <OrderedMap> without leaking internals:\n{out_text}"
    );
    assert!(
        out_text.contains("[<OrderedMap>] : List (OrderedMap a b)"),
        "nested opaque std type should print [<OrderedMap>]:\n{out_text}"
    );
    assert!(
        out_text.contains("… (9900 more)"),
        "10,000-element list should truncate with ellipsis and remaining count:\n{out_text}"
    );
    assert!(
        out_text.contains("ref (Some (Node <cycle>)) : Ref (Option Node)"),
        "cyclic Ref should render <cycle>:\n{out_text}"
    );
}

#[test]
fn repl_respects_columns_width_40_and_120() {
    let script = "{ username = \"ada_lovelace\"; role = \"admin\"; active = true }\n:quit\n";
    let run_with_cols = |cols: &str| {
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(["repl"])
            .current_dir(&repo)
            .env("PATH", "")
            .env("COLUMNS", cols)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn flick repl");
        child
            .stdin
            .take()
            .expect("piped stdin")
            .write_all(script.as_bytes())
            .expect("write repl stdin");
        let out = child.wait_with_output().expect("wait repl");
        assert!(
            out.status.success(),
            "repl failed (COLUMNS={cols}): status={:?}\nstdout={}\nstderr={}",
            out.status,
            stdout(&out),
            stderr(&out)
        );
        assert!(
            stderr(&out).is_empty(),
            "unexpected stderr (COLUMNS={cols}): {}",
            stderr(&out)
        );
        stdout(&out)
    };

    let wide = run_with_cols("120");
    let narrow = run_with_cols("40");
    assert!(!wide.contains('\x1b'));
    assert!(!narrow.contains('\x1b'));
    // At width 120 the record and type fit on a single line; at width 40 they wrap across lines.
    assert_eq!(wide.lines().count(), 1, "expected 1 line at 120:\n{wide}");
    assert!(
        narrow.lines().count() >= 5,
        "expected multiline wrap at 40:\n{narrow}"
    );
    assert!(
        narrow.contains("\n  : {"),
        "expected type to wrap cleanly under value at 40:\n{narrow}"
    );
}

mod backend_session;
mod inspect;
mod listen;
mod listen_check;
mod listen_connect;
mod listen_deps;
mod listen_test;
mod measure;
mod replay;
mod search;
mod session_io;
mod views;
