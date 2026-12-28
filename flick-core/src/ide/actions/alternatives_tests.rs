//! Other spellings of a function: a numbered `_`, a composition of the
//! steps a `fun` chains, and a stray `_` wrapped into a section.

use super::tests::{action, applied, main};
use crate::diagnostics::{Severity, codes};

const PROGRAM: &str = "module App.Main exposing (..)

import List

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
fn composition_starts_with_a_path_from_the_parameter() {
    let text = r"module App.Main exposing (..)

import List
import String

type alias User = { email : String; address : { city : String } }

emails : List User -> List String
let emails users = List.map (\u -> String.trim u.email) users

city : User -> String
let city = fun u -> u.address.city |> String.trim
";
    let fixed = rewritten(
        text,
        r"\u ->",
        0,
        "write as the composition `.email >> String.trim`",
    );
    assert!(
        fixed.contains("List.map (.email >> String.trim) users"),
        "{fixed}"
    );
    let fixed = rewritten(text, "u.address.city", 2, "write as the composition");
    assert!(
        fixed.contains("let city = .address.city >> String.trim\n"),
        "{fixed}"
    );
}

#[test]
fn composition_needs_one_complete_path_and_keeps_comments() {
    let text = r"module App.Main exposing (..)

import String

type alias User = { email : String }

join : Show a => a -> String -> String
let join a b = show a ++ b

other : User -> User -> String
let other v = \u -> String.trim v.email

twice : User -> String
let twice = \u -> join u.email u.email

computed : (Unit -> User) -> User -> String
let computed lookup = \u -> join (lookup ()).email u.email

indexed : List String -> (Unit -> Int) -> User -> String
let indexed items next = \u -> join items[next ()] u.email

comment : User -> String
let comment = \u -> String.trim /* keep */ u.email

access : User -> String
let access = \u -> u.email

unfinished : User -> String
let unfinished = \u -> String.trim u.email.
";
    let (f, _) = main(text);
    for (offset, _) in text.match_indices(r"\u ->") {
        let at = super::to_u32(offset);
        assert!(
            action(&f, at, at, "write as the composition").is_none(),
            "{offset}"
        );
    }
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

#[test]
fn a_section_and_the_sections_in_it_become_functions() {
    let text = format!(
        "{PROGRAM}\ncounted : List Int -> List Int\nlet counted xs = List.map (_1 + List.length (List.map (_ * 2) xs)) xs\n"
    );
    let title = "write `(_1 + List.length (List.map (_ * 2) xs))` and the sections";
    let fixed = rewritten(&text, "_1 + List.length", 0, title);
    assert!(
        fixed.contains("List.map (fun x -> x + List.length (List.map (fun x1 -> x1 * 2) xs)) xs"),
        "{fixed}"
    );
}

#[test]
fn a_numbered_section_swaps_its_parameters_and_its_calls() {
    let text = "module App.Main exposing (..)

later : Int -> Int -> Int
let later = (_2 - _1)

used : Int
let used = later 3 10 + later (1 + 1) 4
";
    let (f, text) = main(text);
    let at = f.at("App.Main", "_2 - _1", 0);
    let a = action(&f, at, at, "swap the parameters of `later`").expect("the swap");
    assert_eq!(a.kind, "refactor.rewrite.signature");
    let fixed = applied(&text, &a);
    assert!(fixed.contains("let later = (_1 - _2)"), "{fixed}");
    assert!(
        fixed.contains("let used = later 10 3 + later 4 (1 + 1)"),
        "{fixed}"
    );
    // a use that is no call with both arguments keeps the order
    let partial = text.replace("later (1 + 1) 4", "List.length (List.map (later 1) [2])");
    let (f, _) = main(&partial);
    let at = f.at("App.Main", "_2 - _1", 0);
    assert!(action(&f, at, at, "swap the parameters").is_none());
}

#[test]
fn a_named_effect_set_prevents_swapping_the_arrows_of_a_section() {
    let text = "module App.Main exposing (..)

type alias Live = {Async}

pair : Int -> String ->Live (String, Int)
let pair = (_2, _1)
";
    assert!(!offered(text, "_2, _1", 0, "swap the parameters"));
}
