use crate::common;
use std::fs;

use super::{built_main, success};

#[test]
fn the_type_literals_example_checks_and_is_formatted() {
    let dir = common::example("type-literals", "examples/type-literals-check");
    success(&dir, &["check", "--warnings-as-errors"]);
    success(&dir, &["fmt", "--check"]);
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn the_type_literals_example_prints_its_labels() {
    type_literals_run("js");
}

#[test]
#[ignore = "needs Go"]
fn the_type_literals_example_prints_its_labels_on_go() {
    type_literals_run("go");
}

/// The signatures hold only for the indices the compiler computes; the
/// program prints the values they label.
fn type_literals_run(emit: &str) {
    let dir = common::example("type-literals", &format!("examples/type-literals-{emit}"));
    success(&dir, &["build", "--target", emit]);
    let out = built_main(&dir, emit).output().expect("the example runs");
    assert!(out.status.success(), "{out:?}");
    let expected = fs::read_to_string(dir.join("expected.stdout")).expect("expected.stdout");
    assert_eq!(String::from_utf8_lossy(&out.stdout), expected);
}
