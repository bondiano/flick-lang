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
    assert_eq!(
        lines,
        ["vm", "3 : Int", "switched backend to vm", "7 : Int"],
        "unexpected stdout:\n{out_text}\nstderr:\n{err_text}"
    );
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn repl_backend_js_runs_live_node_session_end_to_end() {
    let script = "\
:backend js
let xs = [1, 2, 3]
List.map (fun x -> x * 2) xs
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
