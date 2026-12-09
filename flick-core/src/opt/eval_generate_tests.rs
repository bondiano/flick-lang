//! The release evaluator runs a strict `[for …]` over known lists and shows
//! a known list, so both become literals; anything else stays a loop or a call.

use super::tests::release;

#[test]
fn strict_for_over_known_lists_folds_to_a_list_literal() {
    let src = "\
module App exposing (picked, crossed, kept, empty, divided, somes)

picked : List Int
let picked =
  let numbers = [5, 3, 8, 1]
  [for n <- numbers; if n > 2 yield n * 10]

crossed : List Int
let crossed = [for x <- [1, 2]; y <- [10, 20]; let s = x + y yield s]

kept : List (Int, String)
let kept = [for (n, s) <- [(1, \"a\"), (2, \"b\")]; if n > 1 yield (n, s)]

empty : List Int
let empty = [for n <- [1, 2]; if n > 5 yield n]

divided : List Int
let divided = [for n <- [1, 0] yield 10 / n]

somes : List Int
let somes = [for Some n <- [Some 1, None, Some 3] yield n]
";
    let js = release(src);
    assert!(js.contains("export const picked = [50, 30, 80];"), "{js}");
    assert!(
        js.contains("export const crossed = [11, 21, 12, 22];"),
        "{js}"
    );
    assert!(js.contains("export const kept = [[2, \"b\"]];"), "{js}");
    assert!(js.contains("export const empty = [];"), "{js}");
    // `/` by zero is `0` on every target, not a trap
    assert!(js.contains("export const divided = [10, 0];"), "{js}");
    // an element the pattern of its clause does not match is skipped
    assert!(js.contains("export const somes = [1, 3];"), "{js}");
    assert!(!js.contains(".push("), "{js}");
}

#[test]
fn show_of_a_known_list_folds_to_its_text() {
    let src = "\
module App exposing (ints, words, nested, generated)

ints : String
let ints = show [5, 3, 8]

words : String
let words = show [\"a\", \"b\"]

nested : String
let nested = show [[1, 2], []]

generated : String
let generated = show [for n <- [5, 3, 8, 1]; if n > 2 yield n * 10]
";
    let js = release(src);
    assert!(js.contains("export const ints = \"[5, 3, 8]\";"), "{js}");
    assert!(
        js.contains(r#"export const words = "[\"a\", \"b\"]";"#),
        "{js}"
    );
    assert!(
        js.contains("export const nested = \"[[1, 2], []]\";"),
        "{js}"
    );
    assert!(
        js.contains("export const generated = \"[50, 30, 80]\";"),
        "{js}"
    );
}

#[test]
fn for_over_an_unknown_list_or_an_unknown_body_stays_a_loop() {
    let src = "\
module App exposing (scaled, shown, cube)

import List

scaled : List Int -> List Int
let scaled xs = [for n <- xs yield n * 10]

shown : List Int -> String
let shown xs = show [for n <- [1, 2] yield n + List.length xs]

cube : List Int
let cube =
  let ds = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  [for a <- ds; b <- ds; c <- ds yield a * 100 + b * 10 + c]
";
    let js = release(src);
    assert!(js.contains("export const scaled = (xs) =>"), "{js}");
    assert!(js.contains("const n = xs[$t3];"), "{js}");
    assert!(!js.contains("export const shown = (xs) => \"["), "{js}");
    assert!(
        js.contains("const $t4 = [1, 2];") && js.contains("const n = $t4[$t7];"),
        "{js}"
    );
    // a thousand elements exceed the evaluator's budgets
    assert!(js.contains("for (const c of ds)"), "{js}");
}
