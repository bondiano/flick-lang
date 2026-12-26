//! Regions over the heap read strings by index and constructors by name.

use flick_core::ir::memory::Name;
use flick_vm::engine::native;
use flick_vm::reference::Heap;

use super::heap_objects::{is_in_place, run_program};
use super::native_regions_support::lower_source;

const SRC: &str = r#"
module Regions.Reads exposing (codes, points, chars, ends, present, tokens, parts, halves, same)

import Host
import List
import String

type Color = Red | Green | Blue
  deriving Eq

type Token = Number Int | Word String | Sign String

texts : Int -> List String
let texts n = ["ab" ++ show n, "", "żółć" ++ show n, "a😀b" ++ show n ++ "é"]

each_code : String -> Int -> List Int -> List Int
let rec each_code text at acc =
  match String.char_code_at at text with
  | Some code -> each_code text (at + 1) (acc ++ [code])
  | None -> acc

each_point : String -> Int -> List Int -> List Int
let rec each_point text at acc =
  match String.code_point_at at text with
  | Some point -> each_point text (if point > 65535 then at + 2 else at + 1) (acc ++ [point])
  | None -> acc

each_char : String -> Int -> List String -> List String
let rec each_char text at acc =
  match String.char_at at text with
  | Some char -> each_char text (at + 1) ([char ++ "."] ++ acc)
  | None -> acc

each_end : String -> Int -> String -> String
let rec each_end text at acc =
  match String.at at text with
  | Some char -> each_end text (at - 1) (acc ++ char)
  | None -> acc

count : String -> Int -> Int
let rec count text at =
  match String.char_at at text with
  | Some _ -> 1 + count text (at + 1)
  | None -> 0

is_digit : Int -> Bool
let is_digit code = code >= 48 && code <= 57

number : String -> Int -> Int -> (Int, Int)
let rec number text at acc =
  match String.char_code_at at text with
  | Some code -> if is_digit code then number text (at + 1) (acc * 10 + code - 48) else (acc, at)
  | None -> (acc, at)

word : String -> Int -> String -> (String, Int)
let rec word text at acc =
  match String.char_at at text with
  | Some char ->
    if char >= "a" && char <= "z" then word text (at + 1) (acc ++ char) else (acc, at)
  | None -> (acc, at)

lex : String -> Int -> List Token -> List Token
let rec lex text at acc =
  match String.char_at at text with
  | None -> acc
  | Some " " -> lex text (at + 1) acc
  | Some char ->
    if char >= "0" && char <= "9" then
      let (value, next) = number text at 0
      lex text next (acc ++ [Number value])
    else if char >= "a" && char <= "z" then
      let (value, next) = word text at ""
      lex text next (acc ++ [Word value])
    else
      lex text (at + 1) (acc ++ [Sign char])

// two constructors without fields are compared by their names
matches : Color -> List Color -> Int -> Int
let rec matches wanted colors acc =
  match colors with
  | [] -> acc
  | [color, ...rest] ->
    matches wanted rest (if color == wanted then acc * 2 + 1 else if color != Blue then acc * 2 else acc)

same : Int ->{IO} (Int, Int)
let same n =
  Host.raw_stdout_line "run"
  let colors = [Red, Green, Blue, if n > 9 then Red else Green]
  (matches Red colors 1, matches Green colors 1)

codes : Int ->{IO} List (List Int)
let codes n =
  let made = texts n
  Host.raw_stdout_line "run"
  List.map (each_code _ 0 []) made

points : Int ->{IO} List (List Int)
let points n =
  let made = texts n
  Host.raw_stdout_line "run"
  List.map (fun text -> each_point (text ++ "!") 0 []) made

chars : Int ->{IO} (List String, List String, List String)
let chars n =
  Host.raw_stdout_line "run"
  (each_char ("ab" ++ show n) 0 [], each_char "" 0 [], each_char ("żół" ++ show n) 0 [])

ends : Int ->{IO} (String, String, String)
let ends n =
  Host.raw_stdout_line "run"
  (each_end ("ab" ++ show n) 1 "", each_end ("abc" ++ show n) (-1) "", each_end "żółć" (-2) "")

// the pair in the last text falls into halves, which join again
split : String -> (List String, String, List Bool)
let split text =
  let chars = each_char text 0 []
  let joined = List.fold_left (++) "" chars
  (chars, joined, List.map (< "\u{E000}") chars)

halves : Int ->{IO} List (List String, String, List Bool)
let halves n =
  let made = texts n
  Host.raw_stdout_line "run"
  List.map split made

present : Int ->{IO} List Int
let present n =
  let made = ["ab" ++ show n, "", "żółć" ++ show n]
  Host.raw_stdout_line "run"
  List.map (fun text -> count text 0 + count text (-1)) made

cut : String -> Int -> List String -> List String
let rec cut text n acc =
  if n < (-3) then acc
  else
    let found = [
      String.take_left n text,
      String.take_right n text,
      String.slice n (n + 2) text,
      String.slice (-n) (-1) text,
      String.substring n 2 text
    ]
    cut text (n - 1) (found ++ acc)

parts : Int ->{IO} List (List String)
let parts n =
  let made = ["ab" ++ show n, "", "żółć" ++ show n ++ "é"]
  Host.raw_stdout_line "run"
  List.map (cut _ (n % 9) []) made

tokens : Int ->{IO} List Token
let tokens n =
  let text = "let x" ++ " = " ++ show (n * 7919) ++ " + (abc * 12)"
  Host.raw_stdout_line "run"
  lex text 0 []
"#;

#[test]
fn strings_are_read_by_index_in_place() {
    if !native::is_native_regions_enabled() {
        return;
    }
    let functions = [
        "codes", "points", "chars", "ends", "present", "tokens", "parts", "same", "halves",
    ];
    let module = "Regions.Reads";
    let entries = functions.map(|function| Name::new(module, function));
    let program = lower_source(SRC, &entries);
    for function in functions {
        for n in [6, 41] {
            let counters = run_program(&program, module, &mut Heap::new(), function, n);
            assert!(is_in_place(&counters), "{function} {n}: {counters:?}");
        }
    }
}
