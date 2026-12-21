//! Whole-program Go specialization fallback (`AC #3`) and local dictionary
//! precedence (`AC #4`) tests (#1049).

use super::specialize_tests::{build_go_program, build_go_with, run_emitted_go};
use crate::codegen::go::specialize::SpecializeConfig;

const POLY_FFI_GO: &str = r#"package main

import "flick.app/flickrt"

func PolyEchoOpt(_ *flickrt.Fiber, v flickrt.Value) flickrt.Value {
	if d, ok := v.(*flickrt.Data); !ok || (d.Tag != "Some" && d.Tag != "None") {
		panic("PolyEchoOpt expected erased *flickrt.Data for Option")
	}
	return v
}

func PolySwapPair(_ *flickrt.Fiber, v flickrt.Value) flickrt.Value {
	pair := v.([]flickrt.Value)
	return []flickrt.Value{pair[1], pair[0]}
}
"#;

const FALLBACK_LIB_SRC: &str = r"module App.FallbackLib exposing (
  AnyShown(..),
  Boxed,
  Nested(..),
  apply_both,
  nested_depth,
  render_any,
  run_boxed,
)

type Nested a = Flat a | Nest (Nested (List a))

nested_depth : forall a. Nested a -> Int
let rec nested_depth value =
  match value with
  | Flat _ -> 0
  | Nest inner -> 1 + nested_depth inner

apply_both : Int -> (forall a. a -> a) -> (Int, String) -> (Int, String)
let rec apply_both steps f (n, s) =
  if steps <= 1 then (f n, f s) else apply_both (steps - 1) f (f n, f s)

type module Boxed =
  type T
  seed : T
  render : T -> String

run_boxed : Int -> Module Boxed -> String
let rec run_boxed steps m =
  if steps <= 1 then unpack m as B in B.render B.seed else run_boxed (steps - 1) m

type AnyShown =
  | Show b => AnyShown b : AnyShown

render_any : AnyShown -> String
let render_any item =
  match item with
  | AnyShown x -> show x
";

#[test]
fn ac3_all_743_fallback_forms_compile_and_run_in_go_release() {
    let src = r#"module App.Main exposing (main)

import String
import Option
import App.FallbackLib exposing (
  AnyShown(..),
  Boxed,
  Nested(..),
  apply_both,
  nested_depth,
  render_any,
  run_boxed,
)
import Host
import Platform
import Std.Base exposing (identity)

poly_echo_opt : Option a -> Option a
foreign pure poly_echo_opt from "./poly_ffi.mjs" "PolyEchoOpt"

poly_swap_pair : (a, b) -> (b, a)
foreign pure poly_swap_pair from "./poly_ffi.mjs" "PolySwapPair"

module IntBoxed exposing (T, seed, render) =
  type alias T = Int

  seed : T
  let seed = 42

  render : T -> String
  let render n = "box=" ++ show n

module BoolBoxed exposing (T, seed, render) =
  type alias T = Bool

  seed : T
  let seed = true

  render : T -> String
  let render b = "flag=" ++ show b

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let xs = poly_swap_pair ("unused", 2)
  let (leaf, _) = xs
  let d = nested_depth (Nest (Nest (Nest (Flat [[[leaf], [20]]]))))
  let (n1, s1) = apply_both leaf identity (4, "o")
  let (n2, s2) = apply_both leaf identity (3, "k")
  let boxed =
    run_boxed leaf (pack IntBoxed as Boxed) ++ "/" ++ run_boxed leaf (pack BoolBoxed as Boxed)
  let gadt = render_any (AnyShown (Some 99)) ++ "," ++ render_any (AnyShown "hi")
  let echoed = poly_echo_opt (Some 99)
  let swapped = poly_swap_pair (5, "hi")
  let out =
    String.join "|" [
      show d,
      show (n1 + n2) ++ ":" ++ s1 ++ s2,
      boxed,
      gadt,
      show (Option.with_default 0 echoed),
      show swapped,
    ]
  Platform.stdout_line out
"#;
    let extra = [
        ("src/App/FallbackLib.fl", FALLBACK_LIB_SRC),
        ("src/App/poly_ffi.go", POLY_FFI_GO),
    ];
    let (rel_art, rel_diags, reports) =
        build_go_with(src, &extra, true, &SpecializeConfig::default());
    assert!(rel_diags.is_empty(), "release diagnostics: {rel_diags:#?}");
    assert_eq!(reports.len(), 1);
    assert!(
        reports[0].stats.fallback_definitions >= 3,
        "expected #743 fallback definitions to be recorded: {:?}",
        reports[0]
    );

    let (dbg_art, dbg_diags, _) = build_go_with(src, &extra, false, &SpecializeConfig::default());
    assert!(dbg_diags.is_empty(), "debug diagnostics: {dbg_diags:#?}");

    let expected = "3|7:ok|box=42/flag=true|Some 99,\"hi\"|99|(\"hi\", 5)";
    assert_eq!(run_emitted_go(&rel_art).trim(), expected);
    assert_eq!(run_emitted_go(&dbg_art).trim(), expected);
}

#[test]
fn ac4_local_and_unpacked_dictionaries_preserve_precedence_at_same_type() {
    let src = r##"module App.Main exposing (main)

import List
import EqHash
import Std.Base exposing (identity)
import HashSet
import Host
import Platform

type module CustomShow =
  type Item = Int
  class Show = Prelude.Show
  dict : Show.Dict Item
  instance Show Item from dict

module HashShow exposing (Item, Show(..), dict) =
  import Prelude exposing (Show(..))

  type alias Item = Int

  dict : Show.Dict Item
  let dict = Show.dictionary { show = fun n -> "#" ++ show n }

module StarShow exposing (Item, Show(..), dict) =
  import Prelude exposing (Show(..))

  type alias Item = Int

  dict : Show.Dict Item
  let dict = Show.dictionary { show = fun n -> "*" ++ show n }

packed_hash : Module CustomShow
let packed_hash = pack HashShow as CustomShow

packed_star : Module CustomShow
let packed_star = pack StarShow as CustomShow

shown : Show a => a -> String
let shown x = "<" ++ show x ++ ">"

set_size_with : (Int -> Int -> Bool)^{} -> (Int -> Int)^{} -> List Int -> Int
let set_size_with eq_fn hash_fn xs =
  EqHash.with eq_fn hash_fn (fun w ->
    let s = List.fold_left (HashSet.insert _2 _1) (HashSet.with w) xs
    HashSet.size s
  )

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let h = unpack packed_hash as H in show 5 ++ " " ++ shown 6 ++ " " ++ show (Some 5)
  let s = unpack packed_star as S in show 5 ++ " " ++ shown 6 ++ " " ++ show (Some 5)
  let c = show 5 ++ " " ++ shown 6 ++ " " ++ show (Some 5)
  let exact_sz = set_size_with (==) identity [1, 11, 21, 2]
  let mod10_sz = set_size_with (fun a b -> a % 10 == b % 10) (% 10) [1, 11, 21, 2]
  Platform.stdout_line (
    h ++ " | " ++ s ++ " | " ++ c ++ " | " ++ show exact_sz ++ " vs " ++ show mod10_sz
  )
"##;
    let (rel_art, rel_diags) = build_go_program(src, true);
    assert!(rel_diags.is_empty(), "release diagnostics: {rel_diags:#?}");
    let (dbg_art, dbg_diags) = build_go_program(src, false);
    assert!(dbg_diags.is_empty(), "debug diagnostics: {dbg_diags:#?}");

    let expected = "#5 <#6> Some #5 | *5 <*6> Some *5 | 5 <6> Some 5 | 4 vs 2";
    assert_eq!(run_emitted_go(&rel_art).trim(), expected);
    assert_eq!(run_emitted_go(&dbg_art).trim(), expected);
}
