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
