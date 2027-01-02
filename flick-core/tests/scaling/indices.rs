use std::fmt::Write;

use super::assert_linear;

/// Functions between two computed lists of `length` numbers whose rest is a
/// variable, so each stays a chain of constructors that never becomes a list.
fn open_lists(length: usize) -> String {
    let mut out = String::from(
        "module App.Open exposing (..)

type Tag (xs : List Nat) = Tag

type Onto : Nat -> List Nat -> List Nat
type let rec Onto n rest =
  match n with
  | 0 -> rest
  | Succ m -> Cons n (Onto m rest)
",
    );
    for i in 0..8 {
        let list = format!("Tag (Onto {length} rest)");
        let _ = writeln!(out, "\nf{i} : {list} -> {list}\nlet f{i} x = x");
    }
    out
}

#[test]
fn lists_with_an_unknown_rest_compare_in_linear_time() {
    assert_linear("open lists", open_lists, 120);
}
