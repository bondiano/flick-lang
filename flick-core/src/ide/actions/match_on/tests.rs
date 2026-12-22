use super::super::tests::{action, applied, main};
use crate::diagnostics::{Severity, codes};
use crate::ide::tests::fixture_of;

fn rewrite(text: &str, needle: &str, title: &str) -> String {
    let (fixture, _) = main(text);
    let at = fixture.at("App.Main", needle, 0);
    let selected = action(&fixture, at, at, title)
        .unwrap_or_else(|| panic!("missing {title}: {:?}", fixture.ide().analysis.diagnostics));
    let fixed = applied(text, &selected);
    let (checked, _) = main(&fixed);
    let diagnostics = &checked.ide().analysis.diagnostics;
    assert!(
        diagnostics
            .iter()
            .all(|d| d.severity != Severity::Error && d.code != codes::T010),
        "{fixed}\n{diagnostics:?}"
    );
    fixed
}

#[test]
fn matches_the_entire_result_call_once_with_imported_constructor_names() {
    let text = "module App.Main exposing (..)

import App.Shapes as S

load : Float -> S.Shape
let load n = S.Circle n

run : Float -> Int
let run value =
  load value
";
    let fixed = rewrite(text, "load value", "pattern match on `load value`");
    assert_eq!(fixed, text.replace("load value", "match load value with\n    | S.Circle _ -> todo\n    | S.Rect _ _ -> todo\n    | S.Empty -> todo"));
}

#[test]
fn does_not_match_a_nested_argument_or_an_opaque_result() {
    let text = "module App.Main exposing (..)

import App.Secret

run : Int -> Int
let run n = App.Secret.read (App.Secret.wrap n)

make : Int -> App.Secret.Secret
let make value = App.Secret.wrap value
";
    let secret = "module App.Secret exposing (Secret, read, wrap)

type Secret = Hidden Int
wrap : Int -> Secret
let wrap n = Hidden n
read : Secret -> Int
let read (Hidden n) = n
";
    let fixture = fixture_of(&[("src/App/Secret.fl", secret), ("src/App/Main.fl", text)]);
    for needle in ["App.Secret.wrap n", "App.Secret.wrap value"] {
        let at = fixture.at("App.Main", needle, 0);
        assert!(action(&fixture, at, at, "pattern match on").is_none());
    }
}

#[test]
fn expands_only_the_final_wildcard_preserving_comments_and_body() {
    let text = "module App.Main exposing (..)

import App.Shapes as S

size : S.Shape -> Int
let size shape =
  match shape with
  | S.Circle radius -> if radius > 0 then 1 else 0
  | /* remaining */ _ -> 2 // keep
";
    let fixed = rewrite(text, "_ -> 2", "expand wildcard pattern");
    assert_eq!(fixed, text.replace("_ -> 2", "S.Rect _ _ | S.Empty -> 2"));
}

#[test]
fn expands_the_remaining_prelude_variant() {
    let text = "module App.Main exposing (..)

size : Option Int -> Int
let size value =
  match value with
  | None -> 0
  | _ -> 1
";
    assert_eq!(
        rewrite(text, "_ ->", "expand wildcard pattern"),
        text.replace("_ ->", "Some _ ->")
    );
}

#[test]
fn refuses_partial_guarded_and_nonfinal_wildcards() {
    for arms in [
        "| Some 1 -> 0\n  | _ -> 1",
        "| Some n when n > 0 -> 0\n  | _ -> 1",
        "| _ when false -> 1\n  | Some _ -> 2\n  | None -> 3",
        "| _ -> 1\n  | None -> 2",
        "| None -> 0\n  | _ when true -> 1",
    ] {
        let text = format!(
            "module App.Main exposing (..)\n\nsize : Option Int -> Int\nlet size value =\n  match value with\n  {arms}\n"
        );
        let (fixture, _) = main(&text);
        let at = fixture.at("App.Main", "_", 0);
        assert!(
            action(&fixture, at, at, "expand wildcard pattern").is_none(),
            "{arms}"
        );
    }
}
