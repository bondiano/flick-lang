//! Other spellings of a function: a numbered `_`, a composition of the
//! steps a `fun` chains, and a stray `_` wrapped into a section.

use super::tests::{action, applied, main};
use crate::diagnostics::{Severity, codes};

const PROGRAM: &str = "module App.Main exposing (..)

type alias Item = { price : Float; name : String }

double : Int -> Int
let double n = n * 2

inc : Int -> Int
let inc n = n + 1

prices : List Item -> List Float
let prices items = List.map (_.price * 0.9) items

nested : List Int -> List Int
let nested xs = List.map (fun x -> double (inc x)) xs

piped : List Int -> List Int
let piped xs = List.map (fun x -> x |> inc |> double) xs

composed : Int -> Int
let composed = inc >> double

reads : Int -> Int
let reads y = (fun x -> double (inc y + x)) 1
";

/// `text` after the action titled `title` at `needle` plus `shift`, checked
/// to have no errors but the T097 a longer spelling is the subject of.
fn rewritten(text: &str, needle: &str, shift: u32, title: &str) -> String {
    let (f, text) = main(text);
    let at = f.at("App.Main", needle, 0) + shift;
    let a = action(&f, at, at, title).unwrap_or_else(|| panic!("{title} at {needle}"));
    let fixed = applied(&text, &a);
    let checked = main(&fixed).0;
    let errors: Vec<_> = (checked.ide().analysis.diagnostics.iter())
        .filter(|d| d.severity == Severity::Error && d.code != codes::T097)
        .collect();
    assert!(errors.is_empty(), "{fixed}\n{errors:?}");
    fixed
}

fn offered(text: &str, needle: &str, shift: u32, title: &str) -> bool {
    let (f, _) = main(text);
    let at = f.at("App.Main", needle, 0) + shift;
    action(&f, at, at, title).is_some()
}

#[test]
fn an_anonymous_placeholder_is_numbered() {
    let fixed = rewritten(PROGRAM, "_.price", 0, "number `_` as `_1`");
    assert!(fixed.contains("List.map (_1.price * 0.9) items"), "{fixed}");
}

#[test]
fn a_chain_of_calls_of_its_parameter_is_a_composition() {
    let fixed = rewritten(PROGRAM, "fun x -> double", 1, "write as the composition");
    assert!(fixed.contains("List.map (inc >> double) xs"), "{fixed}");
    let fixed = rewritten(PROGRAM, "fun x -> x |>", 1, "write as the composition");
    assert!(fixed.contains("List.map (inc >> double) xs"), "{fixed}");
    // a step that reads more than the parameter is no composition
    assert!(!offered(
        PROGRAM,
        "fun x -> double (inc y",
        1,
        "write as the composition"
    ));
}

#[test]
fn a_stray_hole_is_wrapped_into_a_section() {
    let broken = format!("{PROGRAM}\nhalf : Float -> Float\nlet half = _ * 0.5\n");
    let fixed = rewritten(&broken, "_ * 0.5", 0, "make `_ * 0.5` a function");
    assert!(fixed.contains("let half = (_ * 0.5)"), "{fixed}");
    assert!(!offered(PROGRAM, "_.price", 0, "make `"));
}

#[test]
fn a_composition_is_written_from_its_other_end_and_back() {
    let fixed = rewritten(PROGRAM, "inc >> double", 5, "write as `double << inc`");
    assert!(fixed.contains("let composed = double << inc"), "{fixed}");
    let back = rewritten(&fixed, "double << inc", 8, "write as `inc >> double`");
    assert_eq!(back, PROGRAM);
}

#[test]
fn a_part_of_a_section_that_reads_no_placeholder_is_bound_once() {
    let text = format!(
        "{PROGRAM}\nscaled : Int -> List Int -> List Int\nlet scaled y xs =\n  List.map (_1 * (y + 1) + _1) xs\n"
    );
    let (f, text) = main(&text);
    let start = f.at("App.Main", "y + 1", 0);
    let title = "evaluate `y + 1` once";
    let a = action(&f, start, start + 5, title).expect("the binding");
    assert_eq!(a.kind, "refactor.extract");
    let fixed = applied(&text, &a);
    assert!(
        fixed.contains(
            "let scaled y xs =\n  let captured = y + 1\n  List.map (_1 * captured + _1) xs"
        ),
        "{fixed}"
    );
    let checked = main(&fixed).0;
    let errors: Vec<_> = (checked.ide().analysis.diagnostics.iter())
        .filter(|d| d.severity == Severity::Error && d.code != codes::T097)
        .collect();
    assert!(errors.is_empty(), "{fixed}\n{errors:?}");
    // what reads the placeholder stays in the section
    let reads = f.at("App.Main", "_1 * (y", 0);
    assert!(action(&f, reads, reads + 12, "evaluate `").is_none());
}
