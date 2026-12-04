//! The examples of type-level computation: numbers and symbols, and
//! policies over effect rows.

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

#[test]
fn the_row_policies_example_checks_and_is_formatted() {
    let dir = common::example("row-policies", "examples/row-policies-check");
    success(&dir, &["check", "--warnings-as-errors"]);
    success(&dir, &["fmt", "--check"]);
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn the_row_policies_example_prints_what_its_policies_allow() {
    row_policies_run("js");
}

#[test]
#[ignore = "needs Go"]
fn the_row_policies_example_prints_what_its_policies_allow_on_go() {
    row_policies_run("go");
}

/// The computed types hold for the handwritten ones; the program prints
/// what the public jobs fetch and what the audit log noted.
fn row_policies_run(emit: &str) {
    let dir = common::example("row-policies", &format!("examples/row-policies-{emit}"));
    success(&dir, &["build", "--target", emit]);
    let out = built_main(&dir, emit).output().expect("the example runs");
    assert!(out.status.success(), "{out:?}");
    let expected = fs::read_to_string(dir.join("expected.stdout")).expect("expected.stdout");
    assert_eq!(String::from_utf8_lossy(&out.stdout), expected);
}
