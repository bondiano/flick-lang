//! Sections and application holes written as the `fun` they stand for,
//! with parameters no name in scope has; the result checks clean.

use super::tests::{action, applied, main};
use crate::diagnostics::{Severity, codes};

const PROGRAM: &str = "module App.Main exposing (..)

import List

type alias Item = { price : Float }

later : Int -> Int -> Int
let later = (_2 - _1)

tenth : Float -> Float
let tenth = (10.0 /)

half : Float -> Float
let half = (/ 2.0)

add : Int -> Int -> Int
let add = (+)

paired : Int -> (Int, Int)
let paired = (_, 0)

prices : List Item -> List Float
let prices items = List.map (_.price * 0.9) items

capped : List Int -> List Int
let capped xs = List.map (add _ 3) xs

shifted : Int -> List Int -> List Int
let shifted x xs = List.map (_ + x) xs

nested : List Int -> List Int
let nested xs = List.map (_1 + List.length (List.map (_ * 2) xs)) xs
";

/// `PROGRAM` after expanding the section at `needle` plus `shift`, checked
/// to have no errors but the T097 the written `fun` is the subject of.
fn expanded(needle: &str, shift: u32) -> String {
    let (f, text) = main(PROGRAM);
    let at = f.at("App.Main", needle, 0) + shift;
    let a = action(&f, at, at, "write `").unwrap_or_else(|| panic!("an action at {needle}"));
    assert_eq!(a.kind, "refactor.rewrite");
    let fixed = applied(&text, &a);
    let checked = main(&fixed).0;
    let errors: Vec<_> = (checked.ide().analysis.diagnostics.iter())
        .filter(|d| d.severity == Severity::Error && d.code != codes::T097)
        .collect();
    assert!(errors.is_empty(), "{fixed}\n{errors:?}");
    fixed
}

#[test]
fn each_section_becomes_the_function_it_stands_for() {
    for (needle, shift, want) in [
        ("(_2 - _1)", 1, "let later = (fun a b -> b - a)"),
        ("(10.0 /)", 1, "let tenth = (fun x -> 10.0 / x)"),
        ("(/ 2.0)", 1, "let half = (fun x -> x / 2.0)"),
        ("(+)", 1, "let add = (fun a b -> a + b)"),
        ("(_, 0)", 1, "let paired = (fun x -> (x, 0))"),
        ("(_.price", 1, "List.map (fun x -> x.price * 0.9) items"),
    ] {
        let fixed = expanded(needle, shift);
        assert!(fixed.contains(want), "{needle}: {fixed}");
    }
}

#[test]
fn an_application_hole_becomes_a_function_of_its_argument() {
    let fixed = expanded("add _ 3", 4);
    assert!(fixed.contains("List.map (fun x -> add x 3) xs"), "{fixed}");
}

#[test]
fn a_parameter_takes_a_name_no_name_in_scope_has() {
    let fixed = expanded("(_ + x)", 1);
    assert!(fixed.contains("List.map (fun x1 -> x1 + x) xs"), "{fixed}");
}

#[test]
fn only_the_innermost_section_around_the_cursor_is_expanded() {
    let fixed = expanded("(_ * 2)", 1);
    assert!(
        fixed.contains("List.map (_1 + List.length (List.map (fun x -> x * 2) xs)) xs"),
        "{fixed}"
    );
}

const CAUGHT: &str = "module App.Main exposing (..)

import List

type error Missing = Missing String

service Store =
  load : String ->{; Missing} Int

handled : String ->{Store} Int
let handled =
  (Store.load _1 catch
  | Missing _ -> 0)

counted : String ->{Store} Int
let counted =
  (Store.load _1 + List.length (List.map (_ * 2) [1]) catch
  | Missing _ -> 0)

priced : String ->{Store} Int
let priced =
  (Store.load _1 catch // the café's price
  | Missing _ -> 0)
";

/// `CAUGHT` after the action at `needle` plus one whose title ends with
/// `ending`, checked to have no errors but the T097 of the written `fun`.
fn caught(needle: &str, ending: &str) -> String {
    let (f, text) = main(CAUGHT);
    let at = f.at("App.Main", needle, 0) + 1;
    let file = f.file("App.Main");
    let a = (f.ide().actions(file, at, at).into_iter())
        .find(|a| a.title.starts_with("write `") && a.title.ends_with(ending))
        .unwrap_or_else(|| panic!("an action at {needle}"));
    let fixed = applied(&text, &a);
    let checked = main(&fixed).0;
    let errors: Vec<_> = (checked.ide().analysis.diagnostics.iter())
        .filter(|d| d.severity == Severity::Error && d.code != codes::T097)
        .collect();
    assert!(errors.is_empty(), "{fixed}\n{errors:?}");
    fixed
}

#[test]
fn a_section_over_several_lines_keeps_its_layout_as_a_function() {
    // its later lines move right as far as its first line grew, so the
    // arms of its `catch` stay past the `fun`
    let fixed = caught("(Store.load _1 catch", "` as a function");
    assert!(
        fixed.contains("  (fun x -> Store.load x catch\n          | Missing _ -> 0)"),
        "{fixed}"
    );
    let fixed = caught("(Store.load _1 +", "` and the sections in it as functions");
    assert!(
        fixed.contains("(List.map (fun x1 -> x1 * 2) [1]) catch\n                     | Missing"),
        "{fixed}"
    );
    // a line may hold a character wider than a byte
    let fixed = caught("(Store.load _1 catch // the", "` as a function");
    assert!(
        fixed.contains(
            "(fun x -> Store.load x catch // the café's price\n          | Missing _ -> 0)"
        ),
        "{fixed}"
    );
}
