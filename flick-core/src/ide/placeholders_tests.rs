//! Which legacy `_digits` names the migration renames.

use super::placeholders::{Decision, fresh_prefix, substitute};
use super::tests::fixture_of;

/// The `(old spelling, decision)` of each spot of `source`, a module `App.A`.
fn decide(source: &str) -> Vec<(String, Decision)> {
    let prefix = fresh_prefix([source]);
    let s = substitute(source, &prefix);
    let f = fixture_of(&[("src/App/A.fl", &s.text)]);
    let decisions = f.ide().placeholder_decisions(f.file("App.A"), &s.spots);
    s.spots
        .iter()
        .map(|s| s.old.clone())
        .zip(decisions)
        .collect()
}

fn all(spelling: &str, n: usize, d: Decision) -> Vec<(String, Decision)> {
    vec![(spelling.to_owned(), d); n]
}

#[test]
fn private_names_locals_fields_and_type_variables_are_renamed() {
    let source = "module App.A exposing (main)

type alias Pair = { _1 : Int; second : Int }

swap : (_1, b) -> (b, _1)
let swap (x, y) = (y, x)

helper : Pair -> Int -> Int
let helper p _2 =
  let _1 = p._1
  _1 + _2

main : Unit -> Int
let main () = helper { _1 = 1; second = 2 } 3
";
    let decided = decide(source);
    assert!(
        decided.iter().all(|(_, d)| *d == Decision::Rename),
        "{decided:?}"
    );
    assert_eq!(decided.len(), 9);
}

#[test]
fn a_free_placeholder_stays_and_a_mixed_owner_is_ambiguous() {
    assert_eq!(
        decide("module App.A exposing (f)\n\nf : Int -> Int\nlet f = (_1 + 1)\n"),
        all("_1", 1, Decision::Placeholder)
    );
    let decided =
        decide("module App.A exposing (f)\n\nlet _1 = 10\n\nf : Int -> Int\nlet f = (_1 + _2)\n");
    assert_eq!(
        decided,
        [
            ("_1".to_owned(), Decision::Rename),
            ("_1".to_owned(), Decision::Ambiguous),
            ("_2".to_owned(), Decision::Ambiguous),
        ]
    );
}

#[test]
fn a_mixed_owner_is_ambiguous_whichever_comes_first() {
    let decided =
        decide("module App.A exposing (f)\n\nlet _1 = 10\n\nf : Int -> Int\nlet f = (_2 - _1)\n");
    assert_eq!(
        decided,
        [
            ("_1".to_owned(), Decision::Rename),
            ("_2".to_owned(), Decision::Ambiguous),
            ("_1".to_owned(), Decision::Ambiguous),
        ]
    );
}

#[test]
fn exposed_constructors_expose_no_other_name() {
    let decided = decide(
        "module App.A exposing (main, Shape(..))\n\ntype Shape = Dot\n\n_1 : Int -> Int\nlet _1 x = x\n\nmain : Unit -> Int\nlet main () = _1 1\n",
    );
    assert_eq!(decided, all("_1", 3, Decision::Rename));
}

#[test]
fn an_exposed_name_is_reported_with_its_uses() {
    let decided = decide(
        "module App.A exposing (_1, g)\n\n_1 : Int\nlet _1 = 1\n\ng : Int\nlet g = _1 + 1\n",
    );
    assert_eq!(decided, all("_1", 4, Decision::Public));
}
