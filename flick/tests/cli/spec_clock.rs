//! The clock that a check is given, against the one that a test is given.

use crate::common::{flick_in, project};

const MANIFEST: &str = "schema-version = 1

[project]
kind = \"lib\"

[dependencies]
std = \"0.5.0\"
machine = \"0.5.0\"
";

/// The same reads of the same moments, and the same timers in the same order.
#[test]
fn the_clock_of_a_check_goes_as_the_clock_of_a_test() {
    let dir = project(
        "spec-clock",
        &[
            ("flick.toml", MANIFEST),
            (
                "src/App/Main.fl",
                "module App.Main exposing (one)\n\nlet one = 1\n",
            ),
            (
                "test/App/ClockTest.fl",
                include_str!("spec_clock/ClockTest.fl"),
            ),
        ],
    );
    let out = flick_in(&dir, &["test", "--target", "vm"]);
    let said = String::from_utf8_lossy(&out.stdout);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{said}{err}");
    assert!(format!("{said}{err}").contains("1 passed"), "{said}{err}");
}
