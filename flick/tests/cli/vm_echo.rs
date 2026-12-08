//! `echo` on the built-in VM target: it writes its place and value to stderr
//! on every tier, as the JS and Go runtimes do.

use std::fs;
use std::path::Path;

use crate::common::project;
use crate::vm::{flick_no_path, stderr, stdout};

#[test]
fn echo_writes_place_and_value_to_stderr_on_every_tier() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let rel = "tests/run/bootstrap/debug.fl";
    let read = |extension: &str| {
        fs::read_to_string(repo.join(rel).with_extension(extension))
            .unwrap_or_else(|e| panic!("read {rel} .{extension}: {e}"))
    };
    let (expected, wanted) = (read("stdout"), read("stderr.contains"));
    for profile in ["debug", "release"] {
        for tier in ["0", "1", "2"] {
            let args = [
                "run",
                "--target",
                "vm",
                "--profile",
                profile,
                "--vm-tier",
                tier,
                rel,
            ];
            let out = flick_no_path(&repo, &args);
            let err = stderr(&out);
            assert_eq!(out.status.code(), Some(1), "{profile} tier {tier}: {err}");
            assert_eq!(stdout(&out), expected, "{profile} tier {tier}");
            // The VM prints the `todo` failure without the `Error: ` prefix of
            // JS and Go, so only the echo lines and the failure's text count.
            let wanted = wanted
                .lines()
                .map(|line| line.trim_start_matches("Error: "));
            for line in wanted.filter(|line| !line.is_empty()) {
                assert!(
                    err.contains(line),
                    "{profile} tier {tier}: no `{line}` in\n{err}"
                );
            }
        }
    }
}

/// An `echo` whose value is dropped still writes: it is the program's output.
#[test]
fn discarded_echo_still_writes_on_the_vm() {
    let dir = project(
        "vm_discarded_echo",
        &[(
            "Main.fl",
            "module App.Main exposing (main)\n\nmain : Unit ->{} Unit\nlet main () =\n  let _ = echo (6 * 7)\n  ()\n",
        )],
    );
    for profile in ["debug", "release"] {
        let out = flick_no_path(
            &dir,
            &["run", "--target", "vm", "--profile", profile, "Main.fl"],
        );
        let err = stderr(&out);
        assert_eq!(out.status.code(), Some(0), "{profile}: {err}");
        assert!(err.contains("App.Main:5 42\n"), "{profile}: {err}");
    }
}
