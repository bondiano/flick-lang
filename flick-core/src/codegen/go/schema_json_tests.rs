//! Issue #1784 tests: compiled typed Go `Schema` JSON codecs for closed
//! `deriving Schema` records, ADTs, lists, tuples, options, results, `BigInt`,
//! `BigDecimal`, and exact debug/release parity on errors and fallback inputs
//! (duplicate keys, out-of-order ADT `_tag`, NaN, unknown and missing keys).

use super::specialize::SpecializeConfig;
use super::specialize_tests::{build_go_program, build_go_with, run_emitted_go};
use crate::build::Artifact;

fn find_go<'a>(artifacts: &'a [Artifact], suffix: &str) -> &'a str {
    artifacts
        .iter()
        .find_map(|a| a.path.ends_with(suffix).then_some(a.contents.as_str()))
        .unwrap_or_else(|| {
            let paths: Vec<_> = artifacts.iter().map(|a| a.path.as_str()).collect();
            panic!("missing `{suffix}` in {paths:?}")
        })
}

fn fn_block<'a>(src: &'a str, header_prefix: &str) -> &'a str {
    let start = src
        .find(header_prefix)
        .unwrap_or_else(|| panic!("missing `{header_prefix}` in:\n{src}"));
    let rest = &src[start..];
    let end = rest
        .find("\n}\n")
        .map_or(rest.len(), |idx| idx + "\n}\n".len());
    &rest[..end]
}

#[test]
fn json_bench_release_streams_typed_structs_and_matches_debug() {
    let json_src = include_str!("../../../../tools/bench/json.fl");
    let (rel_art, rel_diags, _) = build_go_with(json_src, &[], true, &SpecializeConfig::default());
    assert!(rel_diags.is_empty(), "release diagnostics: {rel_diags:#?}");

    let main_go = find_go(&rel_art, "m_App_Main.go");
    let schema_go = find_go(&rel_art, "schema_json.go");
    let round_trip = fn_block(main_go, "func F_App_Main__round_trip(");

    assert!(
        round_trip.contains("EncodeJSON_"),
        "expected compiled EncodeJSON_ in round_trip:\n{round_trip}"
    );
    assert!(
        round_trip.contains("ParseDecodeJSON_"),
        "expected compiled ParseDecodeJSON_ in round_trip:\n{round_trip}"
    );
    assert!(
        !round_trip.contains("flickrt.BoxListDirect"),
        "round_trip should not box typed list for encoding:\n{round_trip}"
    );
    assert!(
        !round_trip.contains("F_Json__stringify"),
        "round_trip should fuse encode_result + Json.stringify:\n{round_trip}"
    );
    assert!(
        schema_go.contains("flickrt.NewJsonReader") && schema_go.contains("WriteJSON_"),
        "expected streaming reader/writer in schema_json.go:\n{schema_go}"
    );
    assert!(
        !schema_go.contains("\"math/big\""),
        "json.fl has no BigInt; schema_json.go should not import math/big:\n{schema_go}"
    );

    let (dbg_art, dbg_diags) = build_go_program(json_src, false);
    assert!(dbg_diags.is_empty(), "debug diagnostics: {dbg_diags:#?}");
    let dbg_out = run_emitted_go(&dbg_art);
    let rel_out = run_emitted_go(&rel_art);
    assert_eq!(dbg_out, rel_out, "debug and release stdout must match");
    assert!(
        !rel_out.trim().is_empty(),
        "expected non-empty json.fl output"
    );
}

const SCHEMA_PARITY_SRC: &str = r#"module App.Main exposing (main)

import BigDecimal
import Codec
import Fail
import Host
import Json
import List
import Platform
import Result
import Schema

type Part = Bolt Float | Panel Float Float | Empty
  deriving Eq, Show, Schema

type alias Item = {
  id : String
  count : Int
  big : BigInt
  note : Option String
  parts : List Part
  tags : List String
  pair : (Int, Bool)
  outcome : Result String Int
  i64 : Int64
  u64 : UInt64
  f32 : Float32
  u : Unit
} deriving Schema

let item_codec = Codec.json Item.schema
let dec_list_codec = Codec.json (Schema.list Schema.decimal)

format_err : SchemaError -> String
let format_err (SchemaError issues) =
  show (List.map (_1.path ++ ": " ++ _1.message) issues)

round_item : Item -> String
let round_item v =
  match Codec.encode_result item_codec v with
  | Err e -> "enc-err:" ++ format_err e
  | Ok j ->
    let s = Json.stringify j
    match Json.parse s with
    | Err e -> "parse-err:" ++ format_err e
    | Ok doc ->
      match Codec.decode_result item_codec doc with
      | Err e -> "dec-err:" ++ format_err e
      | Ok back ->
        s ++ "|parts=" ++ show (List.length back.parts) ++ "|tags=" ++ show (List.length back.tags)

decode_item_str : String -> String
let decode_item_str text =
  match Json.parse text with
  | Err e -> "parse:" ++ format_err e
  | Ok doc ->
    match Codec.decode_result item_codec doc with
    | Err e -> "dec:" ++ format_err e
    | Ok v -> "ok:" ++ v.id ++ ":" ++ show v.count ++ ":" ++ show (List.length v.parts)

round_decimals : List BigDecimal.BigDecimal -> String
let round_decimals xs =
  match Codec.encode_result dec_list_codec xs with
  | Err e -> "dec-enc-err:" ++ format_err e
  | Ok j ->
    let s = Json.stringify j
    match Json.parse s with
    | Err e -> "dec-parse-err:" ++ format_err e
    | Ok doc ->
      match Codec.decode_result dec_list_codec doc with
      | Err e -> "dec-dec-err:" ++ format_err e
      | Ok back -> s ++ "|" ++ show (List.map BigDecimal.to_string back)

main : Unit ->{Host.Console; AppError} Unit
let main () =
  let sample : Item = {
    id = "x\"1\n\u{1F600}"
    count = 42
    big = 123456789012345678901234567890n
    note = Some "hi"
    parts = [Bolt 3.0, Panel 2.0 4.5, Empty]
    tags = ["a", "b"]
    pair = (7, true)
    outcome = Ok 9
    i64 = -9223372036854775808i64
    u64 = 18446744073709551615u64
    f32 = 1.5f32
    u = ()
  }
  Platform.stdout_line (round_item sample)
  // NaN failure path must match exact SchemaError in debug & release
  let nan_sample : Item = { ...sample; parts = [Bolt (0.0 / 0.0)] }
  Platform.stdout_line (round_item nan_sample)
  // Duplicate key last-wins and out-of-order ADT _tag fallback
  let dup_json = "{\"id\":\"first\",\"id\":\"second\",\"count\":7,\"big\":\"1\",\"note\":null,\"parts\":[{\"_0\":5,\"_tag\":\"Bolt\"}],\"tags\":[],\"pair\":[1,false],\"outcome\":{\"err\":\"no\"},\"i64\":\"0\",\"u64\":\"0\",\"f32\":1,\"u\":null}"
  Platform.stdout_line (decode_item_str dup_json)
  // Unknown key before missing key before per-field error
  Platform.stdout_line (decode_item_str "{\"count\":\"bad\",\"extra\":1}")
  Platform.stdout_line (decode_item_str "{\"count\":\"bad\"}")
  Platform.stdout_line (decode_item_str "{bad")
  // BigDecimal list encode/decode streaming
  let d = Result.with_default (BigDecimal.from_integer 0n) (BigDecimal.from_string "12.340")
  Platform.stdout_line (round_decimals [d, BigDecimal.from_integer (-7n)])
  // Effectful Json.parse + Codec.decode fusion (load/json shape)
  let eff_ok =
    try
      let decoded =
        match Json.parse dup_json with
        | Ok doc -> Codec.decode (Codec.general item_codec) doc
        | Err e -> Fail.fail e
      "eff:" ++ decoded.id ++ ":" ++ show (List.length decoded.parts)
    with
    | SchemaError issues -> "eff-err:" ++ show (List.length issues)
  Platform.stdout_line eff_ok
"#;

#[test]
fn typed_schema_json_adt_bigint_decimal_and_fallbacks_match_debug() {
    let (rel_art, rel_diags, _) =
        build_go_with(SCHEMA_PARITY_SRC, &[], true, &SpecializeConfig::default());
    assert!(rel_diags.is_empty(), "release diagnostics: {rel_diags:#?}");
    let schema_go = find_go(&rel_art, "schema_json.go");
    assert!(
        schema_go.contains("EncodeJSON_")
            && schema_go.contains("ParseDecodeJSON_")
            && schema_go.contains("JsonBigIntParse")
            && schema_go.contains("JsonDecimalParse"),
        "expected compiled codecs in schema_json.go:\n{schema_go}"
    );

    let (dbg_art, dbg_diags) = build_go_program(SCHEMA_PARITY_SRC, false);
    assert!(dbg_diags.is_empty(), "debug diagnostics: {dbg_diags:#?}");
    let dbg_out = run_emitted_go(&dbg_art);
    let rel_out = run_emitted_go(&rel_art);
    assert_eq!(
        dbg_out, rel_out,
        "debug vs release mismatch:\n--- debug ---\n{dbg_out}\n--- release ---\n{rel_out}"
    );
    assert!(
        rel_out.contains("ok:second:7:1"),
        "dup key / out-of-order _tag fallback failed:\n{rel_out}"
    );
    assert!(
        rel_out.contains("eff:second:1"),
        "effectful Json.parse + Codec.decode fusion failed:\n{rel_out}"
    );
}

#[test]
fn json_wire_fixture_matches_debug_in_release() {
    // Manifest-less `build_go_with` does not load `Std.Prelude`, so supply
    // explicit `List` and `Schema` imports for the fixture copy.
    let src = include_str!("../../../../tests/run/schema/json_wire.fl").replacen(
        "import Json\n",
        "import Json\nimport List\nimport Schema\n",
        1,
    );
    let expected = include_str!("../../../../tests/run/schema/json_wire.stdout");
    let (rel_art, rel_diags, _) = build_go_with(&src, &[], true, &SpecializeConfig::default());
    assert!(rel_diags.is_empty(), "release diagnostics: {rel_diags:#?}");
    let rel_out = run_emitted_go(&rel_art);
    assert_eq!(rel_out, expected, "json_wire release output mismatch");
}
