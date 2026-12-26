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
pub(super) fn prints_expected(name: &str, emit: &str) {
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

#[test]
fn the_advent_example_checks_proves_and_is_formatted() {
    let dir = common::example("advent-of-typescript-2023", "examples/advent-check");
    success(&dir, &["check", "--warnings-as-errors"]);
    success(&dir, &["fmt", "--check"]);
    success(&dir, &["fmt", "--check", "proofs"]);
    success(&dir, &["prove"]);
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn the_advent_example_prints_a_line_for_each_day() {
    prints_expected("advent-of-typescript-2023", "js");
}

#[test]
#[ignore = "needs Go"]
fn the_advent_example_prints_a_line_for_each_day_on_go() {
    prints_expected("advent-of-typescript-2023", "go");
}

/// A changed result of the puzzle fails where it differs: a glyph row, a
/// cell, a phase, a renamed key, a reversed name, a count, or the verdict
/// a proof claims.
#[test]
fn a_changed_advent_result_is_reported_where_it_differs() {
    let cases = [
        (
            "src/Advent/Day20.fl",
            "\"░░░▀ ░▀ ▀ ▀ ▀ ▀▀▀ ▀ ▀ ░░\",",
            "\"░░░▀ ░▀ ▀ ▀ ▀ ▀▀▀ ▀ ▀ ░\",",
            "check",
            "is not `\"░░░▀ ░▀ ▀ ▀ ▀ ▀▀▀ ▀ ▀ ░\"`",
        ),
        (
            "src/Advent/Day21.fl",
            "(Turn \"❌\"))\nlet move2",
            "(Turn \"⭕\"))\nlet move2",
            "check",
            "`\"❌\"` is not `\"⭕\"`",
        ),
        (
            "src/Advent/Day23.fl",
            "(Won \"🟡\"))\nlet yellow_win",
            "(Won \"🔴\"))\nlet yellow_win",
            "check",
            "`\"🟡\"` is not `\"🔴\"`",
        ),
        (
            "src/Advent/Day07.fl",
            "Shaped { good_dont : Named \"cheat\"; good_play : Named \"fair\" }",
            "Shaped { good_dont : Named \"cheat\"; play : Named \"fair\" }",
            "check",
            "expected `Shaped { good_dont : Named \"cheat\"; play : Named \"fair\" }`",
        ),
        (
            "src/Advent/Day09.fl",
            "-> Spelled \"Dasher\"",
            "-> Spelled \"Dahser\"",
            "check",
            "`\"Dasher\"` is not `\"Dahser\"`",
        ),
        (
            "src/Advent/Day18.fl",
            "Counted (Count ToySack \"👟\") -> Counted 8",
            "Counted (Count ToySack \"👟\") -> Counted 7",
            "check",
            "`8` is not `7`",
        ),
        (
            "proofs/Advent/Sudoku.fl",
            "(Verdict (Validate LatinSquare)) (Verdict No)",
            "(Verdict (Validate LatinSquare)) (Verdict Yes)",
            "prove",
            "FLICK-T080",
        ),
    ];
    for (i, (file, from, to, command, part)) in cases.into_iter().enumerate() {
        let dir = common::example(
            "advent-of-typescript-2023",
            &format!("examples/advent-changed-{i}"),
        );
        let path = dir.join(file);
        let text = fs::read_to_string(&path).expect("the module");
        assert_eq!(text.matches(from).count(), 1, "{file}: {from}");
        fs::write(&path, text.replace(from, to)).expect("changed");
        let out = common::flick_in(&dir, &[command]);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && stderr.contains(part),
            "{file}: {stderr}"
        );
    }
}

#[test]
fn the_type_level_records_example_checks_proves_and_is_formatted() {
    let dir = common::example("type-level-records", "examples/type-level-records-check");
    success(&dir, &["check", "--warnings-as-errors"]);
    success(&dir, &["fmt", "--check"]);
    success(&dir, &["fmt", "--check", "proofs", "test"]);
    success(&dir, &["prove"]);
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn the_type_level_records_example_prints_its_values() {
    prints_expected("type-level-records", "js");
}

#[test]
#[ignore = "needs Go"]
fn the_type_level_records_example_prints_its_values_on_go() {
    prints_expected("type-level-records", "go");
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn the_type_level_records_jobs_recover_missing_and_keep_timeout() {
    let dir = common::example("type-level-records", "examples/type-level-records-test");
    success(&dir, &["test", "--target", "js", "--seed", "7"]);
}

#[test]
fn the_type_level_basics_example_checks_proves_and_is_formatted() {
    let dir = common::example("type-level-basics", "examples/type-level-basics-check");
    success(&dir, &["check", "--warnings-as-errors"]);
    success(&dir, &["fmt", "--check"]);
    success(&dir, &["fmt", "--check", "proofs"]);
    success(&dir, &["prove"]);
}

#[test]
#[ignore = "needs Node and the installed runtime"]
fn the_type_level_basics_example_prints_its_table_and_pair() {
    prints_expected("type-level-basics", "js");
}

#[test]
#[ignore = "needs Go"]
fn the_type_level_basics_example_prints_its_table_and_pair_on_go() {
    prints_expected("type-level-basics", "go");
}

/// A vector claimed longer than `replicate` makes it is a type error, and
/// a wrong closed result is no proof.
#[test]
fn a_wrong_basics_claim_is_refused() {
    let cases = [
        (
            "src/Basics/Vec.fl",
            "pair : Vec 2 String",
            "pair : Vec 3 String",
            "check",
            "FLICK-T003",
        ),
        (
            "proofs/Basics/Laws.fl",
            "(Truths [No, Yes])",
            "(Truths [No, No])",
            "prove",
            "FLICK-T080",
        ),
    ];
    for (i, (file, from, to, command, part)) in cases.into_iter().enumerate() {
        let dir = common::example("type-level-basics", &format!("examples/basics-wrong-{i}"));
        let path = dir.join(file);
        let text = fs::read_to_string(&path).expect("the module");
        assert_eq!(text.matches(from).count(), 1, "{file}: {from}");
        fs::write(&path, text.replace(from, to)).expect("changed");
        let out = common::flick_in(&dir, &[command]);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && stderr.contains(part),
            "{file}: {stderr}"
        );
    }
}
