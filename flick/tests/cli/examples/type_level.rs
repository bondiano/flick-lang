//! The examples of type-level computation: numbers and symbols, policies
//! over effect rows, and a puzzle solved and proved by reduction.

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
    prints_expected("type-literals", "js");
}

#[test]
#[ignore = "needs Go"]
fn the_type_literals_example_prints_its_labels_on_go() {
    prints_expected("type-literals", "go");
}

/// The signatures of the example `name` hold only for the indices the
/// compiler computes; built for `emit`, the program prints what its
/// `expected.stdout` holds.
fn prints_expected(name: &str, emit: &str) {
    let dir = common::example(name, &format!("examples/{name}-{emit}"));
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
    prints_expected("row-policies", "js");
}

#[test]
#[ignore = "needs Go"]
fn the_row_policies_example_prints_what_its_policies_allow_on_go() {
    prints_expected("row-policies", "go");
}

#[test]
fn the_type_recursion_example_checks_and_is_formatted() {
    let dir = common::example("type-recursion", "examples/type-recursion-check");
    success(&dir, &["check", "--warnings-as-errors"]);
    success(&dir, &["fmt", "--check"]);
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn the_type_recursion_example_prints_its_labels() {
    prints_expected("type-recursion", "js");
}

#[test]
#[ignore = "needs Go"]
fn the_type_recursion_example_prints_its_labels_on_go() {
    prints_expected("type-recursion", "go");
}

#[test]
fn the_type_library_example_checks_and_is_formatted() {
    let dir = common::example("type-library", "examples/type-library-check");
    success(&dir, &["check", "--warnings-as-errors"]);
    success(&dir, &["fmt", "--check"]);
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn the_type_library_example_prints_its_labels() {
    prints_expected("type-library", "js");
}

#[test]
#[ignore = "needs Go"]
fn the_type_library_example_prints_its_labels_on_go() {
    prints_expected("type-library", "go");
}

#[test]
fn the_type_level_sonar_example_checks_proves_and_is_formatted() {
    let dir = common::example("type-level-sonar", "examples/type-level-sonar-check");
    success(&dir, &["check", "--warnings-as-errors"]);
    success(&dir, &["fmt", "--check"]);
    success(&dir, &["prove"]);
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn the_type_level_sonar_example_prints_its_answers() {
    prints_expected("type-level-sonar", "js");
}

#[test]
#[ignore = "needs Go"]
fn the_type_level_sonar_example_prints_its_answers_on_go() {
    prints_expected("type-level-sonar", "go");
}
