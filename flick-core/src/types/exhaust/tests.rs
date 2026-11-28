use crate::diagnostics::{Code, codes};
use crate::source::SourceMap;

fn check(source: &str) -> Vec<(Code, String)> {
    let mut sources = SourceMap::default();
    let file = sources.add("RecordExhaust.fl", source);
    crate::check(&sources, file)
        .into_iter()
        .map(|d| (d.code, d.message))
        .collect()
}

#[test]
fn record_with_closed_error_row_reports_missing_variant() {
    let source = "\
module RecordExhaust exposing (..)

type error Gone = Gone
type error Busy = Busy

describe : { cause : Errors {Gone, Busy} } -> Int
let describe r =
  match r with
  | { cause = Gone } -> 1
";
    let diags = check(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].0, codes::T009);
    assert!(diags[0].1.contains("`{ cause = Busy }`"), "{diags:?}");
}

#[test]
fn record_with_closed_error_row_accepts_total_match() {
    let source = "\
module RecordExhaust exposing (..)

type error Gone = Gone
type error Busy = Busy

describe : { cause : Errors {Gone, Busy} } -> Int
let describe r =
  match r with
  | { cause = Gone } -> 1
  | { cause = Busy } -> 2
";
    assert_eq!(check(source), Vec::new());
}

#[test]
fn record_with_indexed_gadt_accepts_total_match() {
    let source = "\
module RecordExhaust exposing (..)

type Tag a =
  | IsNat : Tag Int
  | IsBool : Tag Bool

read_nat : { payload : Tag Int } -> Int
let read_nat r =
  match r with
  | { payload = IsNat } -> 1

read_nat_open : { payload : Tag Int | rest } -> Int
let read_nat_open r =
  match r with
  | { payload = IsNat } -> 1

type alias Boxed a = { payload : a }

read_nat_alias : Boxed (Tag Int) -> Int
let read_nat_alias r =
  match r with
  | { payload = IsNat } -> 1
";
    assert_eq!(check(source), Vec::new());
}

#[test]
fn nested_record_with_closed_error_row_reports_missing_variant() {
    let source = "\
module RecordExhaust exposing (..)

type error Gone = Gone
type error Busy = Busy

type alias Inner = { cause : Errors {Gone, Busy} }

describe : { outer : Inner } -> Int
let describe r =
  match r with
  | { outer = { cause = Gone } } -> 1
";
    let diags = check(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].0, codes::T009);
    assert!(
        diags[0].1.contains("`{ outer = { cause = Busy } }`"),
        "{diags:?}"
    );
}

#[test]
fn record_with_correlated_gadt_fields_tracks_shared_index() {
    let total = "\
module RecordExhaust exposing (..)

type Tag a =
  | IsNat : Tag Int
  | IsBool : Tag Bool

agree : { x : Tag a; y : Tag a } -> Bool
let agree r =
  match r with
  | { x = IsNat; y = IsNat } -> true
  | { x = IsBool; y = IsBool } -> false
";
    assert_eq!(check(total), Vec::new());

    let unreachable = "\
module RecordExhaust exposing (..)

type Tag a =
  | IsNat : Tag Int
  | IsBool : Tag Bool

agree : { x : Tag a; y : Tag a } -> Bool
let agree r =
  match r with
  | { x = IsNat; y = IsNat } -> true
  | { x = IsBool; y = IsBool } -> false
  | { x = IsNat; y = IsBool } -> false
";
    let diags = check(unreachable);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].0, codes::T010);
}

#[test]
fn let_pattern_on_record_with_closed_error_row_is_refutable() {
    let source = "\
module RecordExhaust exposing (..)

type error Gone = Gone
type error Busy = Busy

only_gone : { cause : Errors {Gone, Busy} } -> Int
let only_gone r =
  let { cause = Gone } = r
  1
";
    let diags = check(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].0, codes::T009);
    assert!(diags[0].1.contains("`{ cause = Busy }`"), "{diags:?}");
}
