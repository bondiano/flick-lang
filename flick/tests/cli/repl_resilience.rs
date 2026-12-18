//! CLI integration tests for `#1025` REPL resilience:
//! 1. Panic recovery in the printer prints a report, restarts the worker,
//!    restores earlier declarations, and keeps the session alive (`:t` works).
//! 2. `List.range 0 10000000` prints a truncated value within 1 second of
//!    the REPL's CPU time;
//!    `:set print-depth` and `:set print-width` take effect live;
//!    `Console.log` in a 10,500-line loop caps at 10,000 lines and `:output`
//!    retrieves the full buffer.
//! 3. `:set timeout 1s` interrupts an infinite `loop { () }`, runs a `Scope`
//!    finalizer once, reports timeout, and keeps earlier bindings alive.
//! 4. Piped multi-line input uses `#1006`'s validator with zero ANSI escapes;
//!    errors exit 1; repeatable `--eval` and `--keep-going` follow contract.

use std::fs;
use std::io::{BufRead, BufReader, Write as _};
use std::path::Path;
use std::process::{Command, Output, Stdio};
use std::time::Instant;

/// The CPU seconds process `pid` has used, all its threads together; `None`
/// off Linux. Unlike wall-clock time it does not grow while a loaded runner
/// gives the CPU to other processes.
fn cpu_seconds(pid: u32) -> Option<f64> {
    let stat = fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    // after the parenthesized name: field 3 (state) first, utime and stime are 14 and 15
    let fields: Vec<&str> = stat.rsplit_once(')')?.1.split_whitespace().collect();
    let ticks = fields.get(11)?.parse::<u32>().ok()? + fields.get(12)?.parse::<u32>().ok()?;
    // USER_HZ, the unit of both, is 100 on every architecture Linux CI runs on
    Some(f64::from(ticks) / 100.0)
}

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn run_repl(args: &[&str], input: Option<&str>, extra_env: &[(&str, &str)]) -> Output {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_flick"));
    cmd.arg("repl")
        .args(args)
        .current_dir(&repo)
        .env("PATH", "")
        .stdin(if input.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    let mut child = cmd.spawn().expect("spawn flick repl");
    if let Some(script) = input {
        let mut stdin = child.stdin.take().expect("piped stdin");
        stdin
            .write_all(script.as_bytes())
            .expect("write repl stdin");
    }
    child.wait_with_output().expect("wait flick repl")
}

#[test]
fn printer_panic_recovers_restores_declarations_and_keeps_session_alive() {
    let script = "\
let answer = 41
1 + 1
:t answer
answer + 1
:quit
";
    let out = run_repl(
        &["--keep-going"],
        Some(script),
        &[("FLICK_REPL_TEST_PANIC_PRINTER", "1")],
    );
    assert_eq!(
        out.status.code(),
        Some(1),
        "expected exit 1 after panic under --keep-going\nstdout={}\nstderr={}",
        stdout(&out),
        stderr(&out)
    );
    let out_text = stdout(&out);
    let err_text = stderr(&out);
    assert!(
        err_text.contains("1 + 1")
            && err_text.contains("simulated REPL printer panic")
            && err_text.contains("RUST_BACKTRACE=1"),
        "expected phrase, panic message, and RUST_BACKTRACE=1 hint in stderr:\n{err_text}"
    );
    let lines: Vec<&str> = out_text.lines().collect();
    assert_eq!(
        lines,
        ["Int", "42 : Int"],
        "expected `:t answer` and `answer + 1` to work after recovery:\nstdout={out_text}\nstderr={err_text}"
    );
}

#[test]
fn huge_list_truncates_within_one_second_and_respects_print_depth_and_width() {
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
    let mut reader = BufReader::new(child.stdout.take().expect("piped stdout"));

    // Warm up session and List module before timing `List.range 0 10000000`.
    writeln!(stdin, "List.range 0 3").expect("write warmup");
    stdin.flush().expect("flush warmup");
    let mut line = String::new();
    reader.read_line(&mut line).expect("read warmup");
    assert_eq!(line.trim(), "[0, 1, 2] : List Int");

    let start = Instant::now();
    let cpu_start = cpu_seconds(child.id());
    writeln!(stdin, "List.range 0 10000000").expect("write huge range");
    stdin.flush().expect("flush huge range");
    let mut huge_out = String::new();
    loop {
        line.clear();
        let n = reader.read_line(&mut line).expect("read huge list line");
        assert!(n > 0, "unexpected EOF reading List.range output");
        huge_out.push_str(&line);
        if line.contains("List Int") {
            break;
        }
    }
    let wall = start.elapsed().as_secs_f64();
    let cpu = cpu_start.zip(cpu_seconds(child.id())).map(|(a, b)| b - a);
    assert!(
        huge_out.contains("… (9999900 more)"),
        "expected truncated list output:\n{huge_out}"
    );
    // Optimized binaries (`e2e`/`release`) must finish well within 1s; unoptimized
    // `opt-level = 0` debug builds still finish quickly without OOM or hang. The
    // budget is for the REPL's work: on Linux its CPU time, since a CI runner
    // shared with the other tests stretched the wall-clock time of every test.
    let budget_secs = if env!("CARGO_BIN_EXE_flick").contains("/debug/") {
        5.0
    } else {
        1.0
    };
    let spent = cpu.unwrap_or(wall);
    assert!(
        spent < budget_secs,
        "List.range 0 10000000 took {spent:.3}s of {} (expected < {budget_secs:.1}s; {wall:.3}s wall-clock)",
        if cpu.is_some() {
            "CPU time"
        } else {
            "wall-clock time"
        }
    );

    // Verify `:set print-depth` and `:set print-width`.
    writeln!(stdin, ":set print-depth 2").expect("write depth");
    writeln!(stdin, "Some (Some (Some 1))").expect("write nested");
    writeln!(stdin, ":set print-width 40").expect("write width");
    writeln!(
        stdin,
        "{{ username = \"ada_lovelace\"; role = \"admin\"; active = true }}"
    )
    .expect("write record");
    writeln!(stdin, ":quit").expect("write quit");
    stdin.flush().expect("flush rest");
    drop(stdin);

    let mut rest = String::new();
    for entry in reader.lines() {
        rest.push_str(&entry.expect("read line"));
        rest.push('\n');
    }
    let out = child.wait_with_output().expect("wait repl");
    assert!(
        out.status.success(),
        "repl failed: status={:?}\nstderr={}",
        out.status,
        stderr(&out)
    );
    assert!(
        rest.contains("Some (Some …)"),
        "expected print-depth 2 truncation:\n{rest}"
    );
    assert!(
        rest.contains("\n  : {"),
        "expected print-width 40 multiline wrap:\n{rest}"
    );
}

#[test]
fn large_stdout_loop_caps_at_10000_lines_and_output_command_retrieves_full_buffer() {
    let script = "\
import Console
task {
  let mut i = 1
  while i <= 10250 do {
    Console.log (\"row-\" ++ show i)
    i = i + 1
  }
}
:output
:quit
";
    let out = run_repl(&[], Some(script), &[]);
    assert!(
        out.status.success(),
        "repl failed: status={:?}\nstdout_len={}\nstderr={}",
        out.status,
        out.stdout.len(),
        stderr(&out)
    );
    let out_text = stdout(&out);
    let err_text = stderr(&out);
    assert!(err_text.is_empty(), "unexpected stderr:\n{err_text}");
    assert!(!out_text.contains('\x1b'));

    let marker = "… 250 more lines (see :output)";
    let marker_pos = out_text
        .find(marker)
        .unwrap_or_else(|| panic!("missing spill marker `{marker}` in stdout"));
    let before_output = &out_text[..marker_pos];
    let after_marker = &out_text[marker_pos + marker.len()..];

    assert_eq!(
        before_output.lines().count(),
        10_000,
        "inline stdout before marker must be capped at 10,000 lines"
    );
    assert!(
        after_marker.contains("row-10250\n"),
        "expected `:output` to contain trailing lines omitted inline"
    );
    assert!(
        after_marker
            .lines()
            .filter(|l| l.starts_with("row-"))
            .count()
            == 10_250,
        "expected `:output` to emit all 10,250 lines"
    );
}

#[test]
fn timeout_interrupts_infinite_loop_runs_finalizer_once_and_keeps_bindings() {
    let script = "\
import Platform
let n = 41
:set timeout 1s
scope {
  Scope.add_finalizer (task { Platform.stdout_line \"timeout finalizer ran\" })
  loop { () }
}
n + 1
:quit
";
    let out = run_repl(&["--keep-going"], Some(script), &[]);
    assert_eq!(
        out.status.code(),
        Some(1),
        "expected exit 1 after timeout under --keep-going\nstdout={}\nstderr={}",
        stdout(&out),
        stderr(&out)
    );
    let out_text = stdout(&out);
    let err_text = stderr(&out);
    assert!(
        err_text.contains("timed out after 1s"),
        "expected timeout diagnostic on stderr:\n{err_text}"
    );
    assert_eq!(
        out_text.matches("timeout finalizer ran").count(),
        1,
        "expected Scope finalizer to run exactly once:\nstdout={out_text}"
    );
    assert!(
        out_text.contains("42 : Int"),
        "expected earlier binding `n` to remain usable after timeout:\nstdout={out_text}"
    );
}

#[test]
fn piped_multiline_and_eval_exit_codes_and_keep_going_contract() {
    // 1. Multi-line piped input using `#1006` validator: zero ANSI escapes, exit 0.
    let multi = run_repl(&[], Some("1 + 1\nlet x =\n  2\nx\n"), &[]);
    assert!(
        multi.status.success(),
        "piped multiline failed: status={:?}\nstdout={}\nstderr={}",
        multi.status,
        stdout(&multi),
        stderr(&multi)
    );
    assert!(stderr(&multi).is_empty(), "stderr: {}", stderr(&multi));
    let multi_out = stdout(&multi);
    assert!(!multi_out.contains('\x1b'));
    assert_eq!(
        multi_out.lines().collect::<Vec<_>>(),
        ["2 : Int", "2 : Int"]
    );

    // 2. Piped type error exits 1 and stops before later phrases by default.
    let piped_err = run_repl(&[], Some("1 + \"a\"\n2 + 2\n"), &[]);
    assert_eq!(piped_err.status.code(), Some(1));
    assert!(!stdout(&piped_err).contains("4 : Int"));
    assert!(!stderr(&piped_err).is_empty());

    // 3. Piped type error with `--keep-going` continues, still exits 1.
    let piped_keep = run_repl(&["--keep-going"], Some("1 + \"a\"\n2 + 2\n"), &[]);
    assert_eq!(piped_keep.status.code(), Some(1));
    assert_eq!(stdout(&piped_keep).lines().collect::<Vec<_>>(), ["4 : Int"]);

    // 4. Repeatable `--eval` evaluates in order with zero ANSI escapes, exit 0.
    let eval_ok = run_repl(&["--eval", "let x = 2", "--eval", "x + 3"], None, &[]);
    assert!(
        eval_ok.status.success(),
        "eval failed: stdout={}\nstderr={}",
        stdout(&eval_ok),
        stderr(&eval_ok)
    );
    let eval_out = stdout(&eval_ok);
    assert!(!eval_out.contains('\x1b'));
    assert_eq!(eval_out.lines().collect::<Vec<_>>(), ["5 : Int"]);

    // 5. `--eval` stops on error (exit 1); `--eval --keep-going` continues (exit 1).
    let eval_err = run_repl(&["--eval", "1 + \"a\"", "--eval", "2 + 2"], None, &[]);
    assert_eq!(eval_err.status.code(), Some(1));
    assert!(!stdout(&eval_err).contains("4 : Int"));

    let eval_keep = run_repl(
        &["--keep-going", "--eval", "1 + \"a\"", "--eval", "2 + 2"],
        None,
        &[],
    );
    assert_eq!(eval_keep.status.code(), Some(1));
    assert_eq!(stdout(&eval_keep).lines().collect::<Vec<_>>(), ["4 : Int"]);
}
