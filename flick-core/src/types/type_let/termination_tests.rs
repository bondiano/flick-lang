//! Which `type let rec` bodies are kept to reduce, and where a refused one
//! is reported.

use super::{Refusal, admits};
use crate::iface::Namespace;
use crate::ir::tests::check_text;
use crate::types::env::Form;

const HEAD: &str = "module App.Rec exposing (..)\n\
                    import Row exposing (Some, None)\n\
                    kind Truth = Yes | No\n\
                    kind Cell = Empty | Red\n\
                    type Tag (n : Nat) = Tag\n\
                    type Chars (cs : List Char) = Chars\n\
                    type Cells (cs : List Cell) = Cells\n\
                    type Add : Nat -> Nat -> Nat\n\
                    type let Add a b = a + b\n";

/// Each diagnostic of `HEAD` and `body`: its code and where its span starts
/// in `body`.
fn refused(body: &str) -> Vec<(String, usize)> {
    match check_text("App.Rec", &format!("{HEAD}{body}")) {
        Ok(_) => Vec::new(),
        Err(found) => found
            .iter()
            .map(|d| {
                let start = d.span.map_or(0, |s| s.start as usize);
                (d.code.to_string(), start.saturating_sub(HEAD.len()))
            })
            .collect(),
    }
}

/// Where the `n`th `needle` of `body` starts.
fn at(body: &str, needle: &str, n: usize) -> usize {
    body.match_indices(needle).nth(n).expect("in the body").0
}

/// The decreasing parameter of the checked `type let rec` `name`.
fn chosen(body: &str, name: &str) -> Result<Option<usize>, Refusal> {
    let (_, interface) = check_text("App.Rec", &format!("{HEAD}{body}")).expect("checks");
    let export = (interface.exports.iter())
        .find(|e| e.entity.namespace == Namespace::Type && e.entity.name == name)
        .expect("exported");
    let definition = export.definition.as_ref().expect("defined");
    let Form::TypeLet {
        body: Some(body), ..
    } = &definition.form
    else {
        panic!("a kept body");
    };
    admits(body, "App.Rec", name)
}

const FOLD: &str = "type FoldLeft : forall a b. (b -> a -> b) -> b -> List a -> b\n\
                    type let rec FoldLeft step acc xs =\n  match xs with\n  | [] -> acc\n  \
                    | [x, ...rest] -> FoldLeft step (step acc x) rest\n";

const CHARS: &str = "type SymbolChars : Symbol -> List Char\n\
                     type let rec SymbolChars s =\n  match Symbol.Uncons s with\n  | None -> []\n  \
                     | Some (c, rest) -> Cons c (SymbolChars rest)\n";

const RAY: &str = "type Nth : forall k. k -> List k -> Int -> k\n\
                   type let rec Nth default xs i =\n  match xs with\n  | [] -> default\n  \
                   | [x, ...rest] -> if i == 0 then x else Nth default rest (i - 1)\n\
                   type At : List (List Cell) -> (Int, Int) -> Cell\n\
                   type let At board (x, y) = Nth Empty (Nth [] board y) x\n\
                   type Ray : List (List Cell) -> (Int, Int) -> (Int, Int) -> Nat -> List Cell\n\
                   type let rec Ray board (x, y) (dx, dy) n =\n  match n with\n  | 0 -> []\n  \
                   | Succ m -> Cons (At board (x, y)) (Ray board (x + dx, y + dy) (dx, dy) m)\n";

#[test]
fn a_fold_decreases_its_list_while_its_accumulator_grows() {
    let body = format!("{FOLD}six : Tag (FoldLeft Add 0 [1, 2, 3]) -> Tag 6\nlet six t = t\n");
    assert_eq!(refused(&body), []);
    assert_eq!(chosen(&body, "FoldLeft"), Ok(Some(2)));
}

#[test]
fn a_symbol_decreases_by_the_rest_symbol_uncons_gives() {
    let body = format!(
        "{CHARS}chars : Chars (SymbolChars \"🙂ё\") -> Chars ['🙂', 'ё']\nlet chars c = c\n\
         empty : Chars (SymbolChars \"\") -> Chars []\nlet empty c = c\n"
    );
    assert_eq!(refused(&body), []);
    assert_eq!(chosen(&body, "SymbolChars"), Ok(Some(0)));
}

#[test]
fn a_ray_decreases_its_length_while_its_coordinates_change() {
    let body = format!(
        "{RAY}diagonal : Cells (Ray [[Red, Empty], [Empty, Red]] (0, 0) (1, 1) 3) -> Cells [Red, Red, Empty]\n\
         let diagonal c = c\n"
    );
    assert_eq!(refused(&body), []);
    assert_eq!(chosen(&body, "Ray"), Ok(Some(3)));
    assert_eq!(chosen(&body, "Nth"), Ok(Some(1)));
}

#[test]
fn an_admitted_function_may_be_passed_on_by_its_callers() {
    let body = "type Map : forall k l. (k -> l) -> List k -> List l\n\
                type let rec Map f xs =\n  match xs with\n  | [] -> []\n  \
                | [x, ...rest] -> Cons (f x) (Map f rest)\n\
                type Nested : List (List Nat) -> List (List Nat)\n\
                type let Nested = Map (Map (Add 10))\n\
                nested : Tag (Add 0 0) -> Tag 0\nlet nested t = t\n";
    assert_eq!(refused(body), []);
}

#[test]
fn a_call_with_the_same_argument_is_refused_where_it_is() {
    let body = "type Loop : Nat -> Nat\ntype let rec Loop n = Loop n\n";
    assert_eq!(
        refused(body),
        [("FLICK-T103".to_owned(), at(body, "Loop n", 1))]
    );
}

#[test]
fn a_call_through_a_local_alias_is_followed() {
    let body = "type Again : Nat -> Nat\n\
                type let rec Again n =\n  let again = Again\n  again n\n";
    assert_eq!(
        refused(body),
        [("FLICK-T103".to_owned(), at(body, "Again\n", 0))]
    );
    let smaller = "type Down : Nat -> Nat\n\
                   type let rec Down n =\n  let down = Down\n  match n with\n  | 0 -> 0\n  \
                   | Succ m ->\n    let k = m\n    down k\n";
    assert_eq!(refused(smaller), []);
}

#[test]
fn a_function_passed_to_a_callback_inside_itself_is_refused() {
    let body = "type Apply : forall k l. (k -> l) -> k -> l\n\
                type let Apply f x = f x\n\
                type Hidden : Nat -> Nat\n\
                type let rec Hidden n = Apply Hidden n\n";
    assert_eq!(
        refused(body),
        [("FLICK-T104".to_owned(), at(body, "Hidden n", 1))]
    );
}

#[test]
fn a_user_function_cannot_claim_the_witness_of_symbol_uncons() {
    let body = "type Forge : Symbol -> Option (Char, Symbol)\n\
                type let Forge s = Some ('a', s)\n\
                type Forged : Symbol -> List Char\n\
                type let rec Forged s =\n  match Forge s with\n  | None -> []\n  \
                | Some (c, rest) -> Cons c (Forged rest)\n";
    assert_eq!(
        refused(body),
        [("FLICK-T103".to_owned(), at(body, "Forged rest", 0))]
    );
}

#[test]
fn mutual_recursion_is_reported_at_each_function() {
    let body = "type Even : Nat -> Truth\n\
                type let rec Even n =\n  match n with\n  | 0 -> Yes\n  | Succ m -> Odd m\n\
                type Odd : Nat -> Truth\n\
                type let rec Odd n =\n  match n with\n  | 0 -> No\n  | Succ m -> Even m\n";
    assert_eq!(
        refused(body),
        [
            ("FLICK-T104".to_owned(), at(body, "Even n", 0)),
            ("FLICK-T104".to_owned(), at(body, "Odd n", 0)),
        ]
    );
}

#[test]
fn a_cycle_through_a_recursive_function_is_reported_at_both() {
    let body = "type Plain : Nat -> Nat\ntype let Plain n = Back n\n\
                type Back : Nat -> Nat\ntype let rec Back n = Plain n\n";
    assert_eq!(
        refused(body),
        [
            ("FLICK-T096".to_owned(), at(body, "Plain n", 0)),
            ("FLICK-T104".to_owned(), at(body, "Back n", 1)),
        ]
    );
}

#[test]
fn every_call_must_shrink_the_same_parameter() {
    // `a` shrinks in one call and `b` in the other: no single measure
    let body = "type Swap : Nat -> Nat -> Nat\n\
                type let rec Swap a b =\n  match a with\n  | Succ m -> Swap m (b + 1)\n  \
                | 0 ->\n    match b with\n    | Succ n -> Swap (a + 1) n\n    | 0 -> 0\n";
    assert_eq!(
        refused(body),
        [("FLICK-T103".to_owned(), at(body, "Swap (a", 0))]
    );
}
