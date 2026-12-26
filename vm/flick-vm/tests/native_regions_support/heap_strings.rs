//! Regions over the heap make strings, join, compare and test them.

use std::sync::LazyLock;

use flick_core::ir::memory::{Name, Program};
use flick_vm::engine::native;
use flick_vm::reference::Heap;

use super::heap_objects::{is_in_place, run_program};
use super::native_regions_support::lower_source;

const SRC: &str = r#"
module Regions.Strings exposing (made, joined, compared, tested, measured, stored, too_deep)

import Host
import Int
import String

counted : Int -> String -> String
let rec counted n text =
  if n <= 0 then text else counted (n - 1) (text ++ show n ++ ", ")

// the text is still used after it was joined
doubled : Int -> String -> String
let rec doubled n text =
  if n <= 0 then text else doubled (n - 1) (text ++ "-" ++ text)

place : Int -> String -> String -> Int
let rec place n low high =
  if n > 0 then place (n - 1) high low
  else if low == high then 0
  else if low < high then 1
  else if low >= high then 2
  else 3

ranked : Int -> String -> String -> Int
let rec ranked n a b =
  if n > 0 then ranked (n - 1) (a ++ "x") b
  else match compare a b with
    | LT -> 1
    | EQ -> 2
    | GT -> 3

number : Int -> String -> Int
let rec number turns word =
  if turns > 0 then number (turns - 1) word
  else
    match word with
    | "one" -> 1
    | "двa" | "two" -> 2
    | "" -> 0
    | other -> String.length other + 10

named : Int -> Int -> String
let rec named n turns =
  if turns > 0 then named n (turns - 1)
  else if n == 1 then "one"
  else if n == 2 then "two"
  else show n

type alias Named = { name : String; size : Int }

type Names = End | Then String Names

renamed : Int -> Named -> Names -> (Named, Names)
let rec renamed turns item names =
  if turns <= 0 then (item, names)
  else
    let next = { ...item; name = item.name ++ show turns }
    renamed (turns - 1) next (Then item.name names)

deep : Int -> String
let rec deep n = if n <= 0 then "" else show n ++ deep (n - 1)

made : Int ->{IO} (String, String, String, String)
let made n =
  Host.raw_stdout_line "run"
  (counted n "", counted 2 "é", counted 0 "plain", show (n > 2) ++ show 1.5 ++ show (Int.to_float n / 4.0))

joined : Int ->{IO} (String, String)
let joined n =
  let outside = "out" ++ show n
  Host.raw_stdout_line "run"
  (doubled n outside, doubled 2 (outside ++ "𝒳"))

compared : Int ->{IO} (Int, Int, Int, Int, Int, Int)
let compared n =
  let word = "w" ++ show n
  Host.raw_stdout_line "run"
  (
    place n word "w2",
    place 0 "ｚ" "𝒳",
    place 1 word word,
    ranked 0 word "w3",
    ranked n "" "xx",
    ranked 0 "é" word
  )

tested : Int ->{IO} (Int, Int, Int, Int, Int)
let tested n =
  let word = named n 1
  Host.raw_stdout_line "run"
  (number 1 word, number 0 "двa", number 1 "", number 0 "one ", number n "𝒳é")

measured : Int ->{IO} (Int, Int)
let measured n =
  Host.raw_stdout_line "run"
  (String.length (counted n "é𝒳"), String.length (doubled n "ab"))

stored : Int ->{IO} ((Named, Names), (Named, Names))
let stored n =
  let item = { name = "item" ++ show n; size = n }
  Host.raw_stdout_line "run"
  (renamed n item End, renamed 1 item (Then "first" (Then item.name End)))

too_deep : Int ->{IO} (String, String, Int)
let too_deep n =
  let word = counted n "a"
  Host.raw_stdout_line "run"
  (word, counted 9 word, String.length (deep (n * 3000)))
"#;

const MODULE: &str = "Regions.Strings";
const IN_PLACE: [&str; 6] = ["made", "joined", "compared", "tested", "measured", "stored"];

static PROGRAM: LazyLock<Program> = LazyLock::new(|| {
    let entries: Vec<_> = (IN_PLACE.iter().chain(&["too_deep"]))
        .map(|function| Name::new(MODULE, function))
        .collect();
    lower_source(SRC, &entries)
});

#[test]
fn strings_are_made_and_read_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    for function in IN_PLACE {
        for n in 1..=4 {
            let counters = run_program(&PROGRAM, MODULE, &mut Heap::new(), function, n);
            assert!(is_in_place(&counters), "{function} {n}: {counters:?}");
        }
    }
}

#[test]
fn a_bailout_forgets_the_strings_made_before() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let mut heap = Heap::new();
    for _ in 0..2 {
        let counters = run_program(&PROGRAM, MODULE, &mut heap, "too_deep", 3);
        assert!(
            counters.region_calls > counters.region_heap_calls,
            "{counters:?}"
        );
    }
    let counters = run_program(&PROGRAM, MODULE, &mut heap, "made", 3);
    assert!(is_in_place(&counters), "{counters:?}");
}
