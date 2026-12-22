use super::super::tests::{action, applied, main};
use super::super::to_u32;
use crate::diagnostics::{Severity, codes};

fn extract(src: &str, selection: &str) -> Option<String> {
    let (f, text) = main(src);
    let at = f.at("App.Main", selection, 0);
    let a = action(&f, at, at + to_u32(selection.len()), "extract function")?;
    assert_eq!(a.kind, "refactor.extract");
    let edited = applied(&text, &a);
    let checked = main(&edited).0;
    for d in &checked.ide().analysis.diagnostics {
        assert_ne!(d.code, codes::R015, "{edited}\n{d:?}");
        assert_ne!(d.severity, Severity::Error, "{edited}\n{d:?}");
    }
    Some(edited)
}

#[test]
fn passes_free_locals_once_in_order_and_avoids_shadowing() {
    let src = "module App.Main exposing (run)

run : Int -> Int -> Int
let run x y =
  let extracted = 1
  extracted + (y * x + y)
";
    let edited = extract(src, "y * x + y").expect("extract arithmetic");
    assert_eq!(
        edited,
        src.replace(
            "extracted + (y * x + y)",
            "let extracted2 y2 x2 = y2 * x2 + y2\n  extracted + (extracted2 y x)"
        )
    );
}

#[test]
fn keeps_a_pure_call_in_the_original_branch() {
    let src = "module App.Main exposing (run)

double : Int -> Int
let double n = n + n

run : Bool -> Int -> Int
let run ok x =
  if ok then double x else 0
";
    let edited = extract(src, "double x").expect("extract call");
    assert!(edited.contains("let extracted = double"), "{edited}");
    assert!(edited.contains("if ok then extracted x else 0"), "{edited}");
}

#[test]
fn uses_a_canonical_section_when_the_helper_would_trigger_t097() {
    let src = "module App.Main exposing (run)\n\nrun : Int -> Int\nlet run x = x + 1\n";
    let edited = extract(src, "x + 1").expect("extract and shorten");
    assert_eq!(
        edited,
        src.replace(" = x + 1", " =\n  let extracted = (+ 1)\n  extracted x")
    );
}

#[test]
fn expands_a_single_line_body_and_uses_unit_for_no_parameters() {
    let src = "module App.Main exposing (run)\n\nrun : Unit -> Int\nlet run () = 1 + 2\n";
    let edited = extract(src, "1 + 2").expect("extract closed expression");
    assert_eq!(
        edited,
        src.replace(" = 1 + 2", " =\n  let extracted () = 1 + 2\n  extracted ()")
    );
}

#[test]
fn refuses_effects_mutation_comments_partial_selections_and_linear_values() {
    let src = "module App.Main exposing (..)

import Ref

linear type Ticket = Ticket Int

close : Ticket -> Int
let close t =
  match t with
  | Ticket n -> n

run : Ticket -> Int
let run ticket =
  let mut count = 0
  count = count + 1
  let value = close ticket
  value + count

read : Unit ->{State} Int
let read () =
  let r = Ref.make 1
  Ref.get r

inc : Int -> Int
let inc x =
  x /* note */ + 1
";
    let (f, _) = main(src);
    let diagnostics = &f.ide().analysis.diagnostics;
    assert!(
        diagnostics.iter().all(|d| d.severity != Severity::Error),
        "{diagnostics:?}"
    );
    for selection in [
        "close ticket",
        "count + 1",
        "value + count",
        "Ref.get r",
        "x /* note */ + 1",
        "x /* note */ +",
        "value",
    ] {
        let at = f.at("App.Main", selection, 0);
        assert!(
            action(&f, at, at + to_u32(selection.len()), "extract function").is_none(),
            "{selection}"
        );
    }
}
