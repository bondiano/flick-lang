use std::fs;

use super::{common::flick_in, project};

/// A test build with a warning is reused and says it again; it stays
/// refused under `--warnings-as-errors`.
#[test]
#[ignore = "needs Node and pnpm install"]
fn a_reused_test_build_says_its_warnings_again() {
    let dir = project("reused_warnings");
    fs::write(
        dir.join("test/Test/Sample.fl"),
        "module Test.Sample exposing (tests)\n\nimport Test\n\nlet unused = 1\n\ntests : List Test.Test\nlet tests = [Test.test \"adds\" (fun () -> Test.equal 2 (1 + 1))]\n",
    )
    .expect("suite");
    let run = |more: &[&str]| {
        let out = flick_in(&dir, &[&["test", "--filter", "adds"], more].concat());
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        (
            out.status.success(),
            stderr.contains("Reusing test build"),
            stderr.matches("`unused` is never used").count(),
        )
    };
    assert_eq!(run(&[]), (true, false, 1));
    assert_eq!(run(&[]), (true, true, 1));
    assert_eq!(run(&["--warnings-as-errors"]), (false, true, 1));
}
