//! CLI regression tests for `flick test --target vm` discovery, `--list`,
//! `--filter`, `Test.only`, `Test.skip`, and `--forbid-only` across Tier 0 and Tier 1.

use std::fs;
use std::path::Path;
use std::process::{Command, Output};

use crate::common::{APP, project};

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn vm_test(dir: &Path, tier: &str, extra: &[&str]) -> Output {
    let mut args = vec!["test", "--target", "vm", "--vm-tier", tier];
    args.extend_from_slice(extra);
    Command::new(env!("CARGO_BIN_EXE_flick"))
        .args(&args)
        .current_dir(dir)
        .env("PATH", "")
        .output()
        .expect("flick runs without PATH")
}

fn json_report(out: &Output) -> serde_json::Value {
    let text = stdout(out);
    serde_json::from_str(text.trim()).unwrap_or_else(|e| {
        panic!(
            "invalid JSON report ({e}):\nstdout={text}\nstderr={}",
            stderr(out)
        )
    })
}

const MAIN_STUB: &str =
    "module App.Main exposing (main)\n\nmain : Unit -> Unit\nlet main () = ()\n";

#[test]
fn vm_list_and_filter_never_execute_unselected_bodies() {
    let dir = project(
        "vm_test_list_filter_side_effect",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_STUB)],
    );
    let marker = dir.join("noise.marker");
    let marker_str = marker.to_string_lossy().replace('\\', "\\\\");
    let suite = format!(
        r#"module App.SelectTest exposing (tests)

import File
import Test

tests : List Test.Test
let tests = [
  Test.test "selected" (fun () -> Test.equal 1 1),
  Test.effect_test "noise" (task {{
    provide File.node {{
      File.write_text "{marker_str}" "ran"
    }}
  }}),
]
"#
    );
    fs::create_dir_all(dir.join("test/App")).expect("test dir");
    fs::write(dir.join("test/App/SelectTest.fl"), suite).expect("write suite");

    for tier in ["0", "1", "2"] {
        let _ = fs::remove_file(&marker);

        // 1. `--list --filter selected` must print only `selected` and run ZERO bodies.
        let listed = vm_test(&dir, tier, &["--list", "--filter", "selected"]);
        assert!(listed.status.success(), "tier {tier}: {}", stderr(&listed));
        assert_eq!(stdout(&listed), "App.SelectTest > selected\n");
        assert!(
            !marker.exists(),
            "tier {tier}: --list --filter executed unselected `noise` body and created marker"
        );

        // 2. `--forbid-only --filter selected` (positive control when no `only` exists)
        // must execute ONLY `selected` (marker NOT created) and emit valid JSON.
        let filtered = vm_test(
            &dir,
            tier,
            &[
                "--forbid-only",
                "--filter",
                "selected",
                "--seed",
                "7",
                "--reporter",
                "json",
            ],
        );
        assert!(
            filtered.status.success(),
            "tier {tier}: {}",
            stderr(&filtered)
        );
        let report = json_report(&filtered);
        assert_eq!(report["passed"], 1);
        assert_eq!(report["failed"], 0);
        assert_eq!(report["tests"].as_array().map(Vec::len), Some(1));
        assert_eq!(report["tests"][0]["name"], "App.SelectTest > selected");
        assert!(
            !marker.exists(),
            "tier {tier}: --filter selected executed unselected `noise` body"
        );

        // 3. Positive control: `--filter noise` runs `noise` and creates the marker.
        let noise = vm_test(
            &dir,
            tier,
            &["--filter", "noise", "--seed", "7", "--reporter", "json"],
        );
        assert!(
            noise.status.success(),
            "tier {tier}: stdout={}\nstderr={}",
            stdout(&noise),
            stderr(&noise)
        );
        assert!(
            marker.exists(),
            "tier {tier}: positive control `--filter noise` should create marker"
        );
        let _ = fs::remove_file(&marker);
    }
}

#[test]
fn vm_only_skips_ordinary_bodies_and_forbid_only_rejects_before_running() {
    let dir = project(
        "vm_test_only_policy",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_STUB)],
    );
    let marker_only = dir.join("only.marker");
    let marker_other = dir.join("other.marker");
    let marker_only_str = marker_only.to_string_lossy().replace('\\', "\\\\");
    let marker_other_str = marker_other.to_string_lossy().replace('\\', "\\\\");
    let suite = format!(
        r#"module App.OnlyTest exposing (tests)

import File
import Test

tests : List Test.Test
let tests = [
  Test.only (Test.effect_test "selected" (task {{
    provide File.node {{
      File.write_text "{marker_only_str}" "ran-only"
    }}
    Test.check (Test.equal 1 1)
  }})),
  Test.effect_test "ordinary" (task {{
    provide File.node {{
      File.write_text "{marker_other_str}" "ran-ordinary"
    }}
    Test.check (Test.equal 1 1)
  }}),
]
"#
    );
    fs::create_dir_all(dir.join("test/App")).expect("test dir");
    fs::write(dir.join("test/App/OnlyTest.fl"), suite).expect("write suite");

    for tier in ["0", "1", "2"] {
        let _ = fs::remove_file(&marker_only);
        let _ = fs::remove_file(&marker_other);

        // 1. `--forbid-only --reporter json` must reject BEFORE any case runs.
        let forbidden = vm_test(&dir, tier, &["--forbid-only", "--reporter", "json"]);
        assert_eq!(
            forbidden.status.code(),
            Some(1),
            "tier {tier}: expected exit 1:\nstdout={}\nstderr={}",
            stdout(&forbidden),
            stderr(&forbidden)
        );
        assert_eq!(
            stdout(&forbidden),
            "--forbid-only: 1 test is marked only\n  App.OnlyTest > selected\n",
            "tier {tier}: --forbid-only output mismatch"
        );
        assert!(
            !marker_only.exists() && !marker_other.exists(),
            "tier {tier}: --forbid-only must not run any test body"
        );

        // 2. `--list` with `Test.only` lists only the `only` case and runs ZERO bodies.
        let listed = vm_test(&dir, tier, &["--list"]);
        assert!(listed.status.success(), "tier {tier}: {}", stderr(&listed));
        assert_eq!(stdout(&listed), "App.OnlyTest > selected\n");
        assert!(
            !marker_only.exists() && !marker_other.exists(),
            "tier {tier}: --list must not run any test body"
        );

        // 3. Normal run with `Test.only` runs ONLY `selected` and skips `ordinary`.
        let ran = vm_test(&dir, tier, &["--seed", "5", "--reporter", "json"]);
        assert!(
            ran.status.success(),
            "tier {tier}: stdout={}\nstderr={}",
            stdout(&ran),
            stderr(&ran)
        );
        let report = json_report(&ran);
        assert_eq!(report["passed"], 1, "tier {tier}: {report}");
        assert_eq!(report["failed"], 0, "tier {tier}: {report}");
        assert_eq!(report["skipped"], 1, "tier {tier}: {report}");
        assert_eq!(report["tests"][0]["name"], "App.OnlyTest > selected");
        assert_eq!(report["tests"][0]["status"], "passed");
        assert_eq!(report["tests"][1]["name"], "App.OnlyTest > ordinary");
        assert_eq!(report["tests"][1]["status"], "skipped");
        assert!(
            marker_only.exists(),
            "tier {tier}: expected `selected` only test to execute"
        );
        assert!(
            !marker_other.exists(),
            "tier {tier}: ordinary test body must NOT execute when another test is `Test.only`"
        );
    }
}

#[test]
fn vm_only_and_forbid_only_apply_across_multiple_test_modules() {
    let dir = project(
        "vm_test_multi_module_only",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_STUB)],
    );
    let marker_a = dir.join("mod_a.marker");
    let marker_a_str = marker_a.to_string_lossy().replace('\\', "\\\\");
    let mod_a = format!(
        r#"module App.ATest exposing (tests)

import File
import Test

tests : List Test.Test
let tests = [
  Test.effect_test "side_effect" (task {{
    provide File.node {{
      File.write_text "{marker_a_str}" "ran-a"
    }}
  }}),
]
"#
    );
    let mod_b = r#"module App.BTest exposing (tests)

import Test

tests : List Test.Test
let tests = [
  Test.only (Test.group "focused" [
    Test.test "one" (fun () -> Test.equal 1 1),
    Test.test "two" (fun () -> Test.equal 2 2),
  ]),
]
"#;
    fs::create_dir_all(dir.join("test/App")).expect("test dir");
    fs::write(dir.join("test/App/ATest.fl"), mod_a).expect("write ATest");
    fs::write(dir.join("test/App/BTest.fl"), mod_b).expect("write BTest");

    for tier in ["0", "1", "2"] {
        let _ = fs::remove_file(&marker_a);

        // `--forbid-only` must see BTest's `only` tests before executing ATest.
        let forbidden = vm_test(&dir, tier, &["--forbid-only", "--filter", "side_effect"]);
        assert_eq!(
            forbidden.status.code(),
            Some(1),
            "tier {tier}: {forbidden:?}"
        );
        assert_eq!(
            stdout(&forbidden),
            "--forbid-only: 2 tests are marked only\n  App.BTest > focused > one\n  App.BTest > focused > two\n"
        );
        assert!(
            !marker_a.exists(),
            "tier {tier}: --forbid-only ran earlier module before rejecting later module's only"
        );

        // Without `--forbid-only`, ATest's test must be skipped without executing its body.
        let ran = vm_test(&dir, tier, &["--seed", "9", "--reporter", "json"]);
        assert!(ran.status.success(), "tier {tier}: {}", stderr(&ran));
        let report = json_report(&ran);
        assert_eq!(report["passed"], 2, "tier {tier}: {report}");
        assert_eq!(report["failed"], 0, "tier {tier}: {report}");
        assert_eq!(report["skipped"], 1, "tier {tier}: {report}");
        assert!(
            !marker_a.exists(),
            "tier {tier}: ordinary test in earlier module ran despite Test.only in later module"
        );
    }
}

fn assert_timeout_case(dir: &Path, tier: &str, filter: &str, expected_msg: &str) {
    let out = vm_test(
        dir,
        tier,
        &["--timeout", "5ms", "--filter", filter, "--reporter", "json"],
    );
    assert_eq!(
        out.status.code(),
        Some(1),
        "tier {tier} ({filter}): expected exit 1:\nstdout={}\nstderr={}",
        stdout(&out),
        stderr(&out)
    );
    let report = json_report(&out);
    assert_eq!(report["passed"], 0, "tier {tier} ({filter}): {report}");
    assert_eq!(report["failed"], 1, "tier {tier} ({filter}): {report}");
    assert_eq!(report["tests"][0]["status"], "failed");
    assert_eq!(report["tests"][0]["kind"], "timeout");
    assert_eq!(report["tests"][0]["message"], expected_msg);
}

#[test]
fn vm_enforces_per_test_and_cli_timeouts_with_scope_cleanup() {
    let dir = project(
        "vm_test_timeouts",
        &[("flick.toml", APP), ("src/App/Main.fl", MAIN_STUB)],
    );
    let cleanup_marker = dir.join("cleanup.marker");
    let cleanup_str = cleanup_marker.to_string_lossy().replace('\\', "\\\\");
    let suite = format!(
        r#"module App.TimeoutTest exposing (tests)

import Clock
import File
import Resource
import Test
import Host

wait : Int -> BigInt ->{{Host.Clock}} Unit
let rec wait remaining deadline =
  if remaining > 0 && Clock.monotonic_time_nanos () < deadline then
    wait (remaining - 1) deadline

tests : List Test.Test
let tests = [
  Test.timeout 1 (Test.effect_test "explicit_slow" (task {{
    let _res = Resource.acquire_release (task {{ 1 }}) (fun _ ->
      try
        provide File.node {{
          File.write_text "{cleanup_str}" "cleaned"
        }}
      with
      | _ -> ()
    )
    let start = Clock.monotonic_time_nanos ()
    wait 1000000 (start + 100000000n)
    Test.check (Test.is_true "did not spend 100ms"
      (Clock.monotonic_time_nanos () - start >= 100000000n))
  }})),
  Test.effect_test "cli_default_slow" (task {{
    let start = Clock.monotonic_time_nanos ()
    wait 1000000 (start + 100000000n)
    Test.check (Test.is_true "did not spend 100ms"
      (Clock.monotonic_time_nanos () - start >= 100000000n))
  }}),
  Test.test "fast_pass" (fun () -> Test.equal 2 (1 + 1)),
  Test.timeout 2000 (Test.effect_test "longer_override" (task {{
    let start = Clock.monotonic_time_nanos ()
    wait 1000000 (start + 25000000n)
    Test.check (Test.is_true "spent 25ms"
      (Clock.monotonic_time_nanos () - start >= 25000000n))
  }})),
]
"#
    );
    fs::create_dir_all(dir.join("test/App")).expect("test dir");
    fs::write(dir.join("test/App/TimeoutTest.fl"), suite).expect("write TimeoutTest");

    for tier in ["0", "1", "2"] {
        let _ = fs::remove_file(&cleanup_marker);
        assert_timeout_case(&dir, tier, "explicit_slow", "timed out after 1 ms");
        assert!(
            cleanup_marker.exists(),
            "tier {tier}: timed-out effect test must run scope finalizers"
        );
        assert_timeout_case(&dir, tier, "cli_default_slow", "timed out after 5 ms");

        for passing_filter in ["fast_pass", "longer_override"] {
            let out = vm_test(
                &dir,
                tier,
                &[
                    "--timeout",
                    "5ms",
                    "--filter",
                    passing_filter,
                    "--reporter",
                    "json",
                ],
            );
            assert!(
                out.status.success(),
                "tier {tier} ({passing_filter}): stdout={}\nstderr={}",
                stdout(&out),
                stderr(&out)
            );
            assert_eq!(json_report(&out)["passed"], 1);
        }
    }
}
