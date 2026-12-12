//! CLI integration tests for live VM timer scheduling (`flick run --target vm`, #1219).

use std::process::Command;
use std::time::{Duration, Instant};

use crate::common::{APP, project};

#[test]
fn cli_vm_run_live_sleep_elapses_real_monotonic_time_on_reference_and_the_engine() {
    let main = r"
module App.Main exposing (main)

import Host
import Clock
import Effect
import Duration
import Platform

main : Unit ->{Async, Host.Console, Host.Clock} Unit
let main () =
  let before = Clock.monotonic_time_nanos ()
  Effect.sleep (Result.with_default Duration.zero (Duration.millis 150))
  let after = Clock.monotonic_time_nanos ()
  Platform.stdout_line (show (after - before))
";
    let dir = project(
        "vm_live_timer_sleep",
        &[("flick.toml", APP), ("src/App/Main.fl", main)],
    );

    for (label, extra_args) in [
        ("engine-default", &[][..]),
        (
            "engine-explicit",
            &["--vm-tier", "engine", "--native", "off"][..],
        ),
        ("reference", &["--vm-tier", "reference"][..]),
    ] {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_flick"));
        cmd.args(["run", "--target", "vm"])
            .args(extra_args)
            .current_dir(&dir);
        let started = Instant::now();
        let out = cmd.output().expect("flick run --target vm");
        let wall = started.elapsed();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "{label} failed:\nstdout={stdout}\nstderr={stderr}"
        );
        let trimmed = stdout.trim();
        let digits = trimmed.strip_suffix('n').unwrap_or(trimmed);
        let elapsed_ns: u128 = digits
            .parse()
            .unwrap_or_else(|e| panic!("{label} stdout not integer ns: {stdout:?} ({e})"));
        assert!(
            elapsed_ns >= 120_000_000,
            "{label} fast-forwarded Effect.sleep: monotonic delta={elapsed_ns} ns (wall={wall:?})"
        );
        assert!(
            wall >= Duration::from_millis(120),
            "{label} process wall time {wall:?} < 120ms for 150ms sleep"
        );
    }
}
