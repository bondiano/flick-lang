//! CLI integration tests for live console streaming and stdout/stderr ordering
//! in `flick run --target vm` (#1221).

use std::io::{self, BufRead as _, BufReader, Read as _};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use crate::common::{APP, project};

#[test]
fn cli_vm_run_preserves_stdout_stderr_order_on_merged_stream() {
    let main = r#"
module App.Main exposing (main)

import Host
import Platform

main : Unit ->{Host.Console} Unit
let main () =
  Platform.stdout_line "A"
  Platform.stderr_line "B"
  Platform.stdout_line "C"
"#;
    let dir = project(
        "vm_live_console_order",
        &[("flick.toml", APP), ("src/App/Main.fl", main)],
    );

    for (label, extra_args) in [
        ("default", &[][..]),
        (
            "native-explicit",
            &["--vm-tier", "engine", "--native", "on"][..],
        ),
        (
            "engine-explicit",
            &["--vm-tier", "engine", "--native", "off"][..],
        ),
        ("reference", &["--vm-tier", "reference"][..]),
    ] {
        let (mut reader, writer) = io::pipe().expect("os pipe");
        let stderr_writer = writer.try_clone().expect("clone pipe writer");
        let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(["--quiet", "--offline", "run", "--target", "vm"])
            .args(extra_args)
            .current_dir(&dir)
            .stdout(Stdio::from(writer))
            .stderr(Stdio::from(stderr_writer))
            .spawn()
            .expect("spawn flick run");

        let mut combined = String::new();
        reader
            .read_to_string(&mut combined)
            .expect("read merged pipe");
        let status = child.wait().expect("wait flick");
        assert!(status.success(), "{label} failed:\noutput={combined}");
        assert_eq!(
            combined, "A\nB\nC\n",
            "{label} reordered stdout/stderr on merged stream"
        );
    }
}

#[test]
fn cli_vm_run_streams_stdout_before_process_exit_on_reference_and_the_engine() {
    let main = r#"
module App.Main exposing (main)

import Host
import Platform
import Effect
import Duration

main : Unit ->{Async, Host.Console} Unit
let main () =
  Platform.stdout_line "ready"
  Effect.sleep (Result.with_default Duration.zero (Duration.millis 400))
  Platform.stdout_line "done"
"#;
    let dir = project(
        "vm_live_console_stream",
        &[("flick.toml", APP), ("src/App/Main.fl", main)],
    );

    for (label, extra_args) in [
        ("engine-default", &[][..]),
        ("reference", &["--vm-tier", "reference"][..]),
    ] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_flick"))
            .args(["--quiet", "--offline", "run", "--target", "vm"])
            .args(extra_args)
            .current_dir(&dir)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn flick run");

        let stdout = child.stdout.take().expect("piped stdout");
        let mut reader = BufReader::new(stdout);

        let mut first_line = String::new();
        reader.read_line(&mut first_line).expect("read ready line");
        let ready_at = Instant::now();
        let exited_early = child.try_wait().expect("try_wait").is_some();

        let mut second_line = String::new();
        reader.read_line(&mut second_line).expect("read done line");
        let ready_to_done = ready_at.elapsed();

        let mut stderr_text = String::new();
        if let Some(mut stderr) = child.stderr.take() {
            let _ = stderr.read_to_string(&mut stderr_text);
        }
        let status = child.wait().expect("wait flick");
        assert!(
            status.success(),
            "{label} failed:\nfirst={first_line:?}\nsecond={second_line:?}\nstderr={stderr_text}"
        );
        assert_eq!(first_line, "ready\n", "{label} first line mismatch");
        assert_eq!(second_line, "done\n", "{label} second line mismatch");
        assert!(
            !exited_early,
            "{label}: child already exited before parent read 'ready' (output delayed until exit)"
        );
        assert!(
            ready_to_done >= Duration::from_millis(200),
            "{label}: 'ready' and 'done' arrived only {ready_to_done:?} apart (expected >= 200ms live streaming gap)"
        );
    }
}
