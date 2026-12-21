use crate::diagnostics::{Code, codes};
use crate::source::SourceMap;

fn check(source: &str) -> Vec<(Code, String)> {
    let mut sources = SourceMap::default();
    let file = sources.add("Big.fl", source);
    crate::check(&sources, file)
        .into_iter()
        .map(|d| (d.code, d.message))
        .collect()
}

#[test]
fn large_bigint_patterns_are_distinct_from_zero_and_each_other() {
    let source = "\
module Big exposing (tag)

tag : BigInt -> Int
let tag x =
  match x with
  | 0n -> 0
  | 340282366920938463463374607431768211456n -> 1
  | -340282366920938463463374607431768211456n -> 2
  | 340282366920938463463374607431768211457n -> 3
  | _ -> 4
";
    assert_eq!(check(source), Vec::new());
}

#[test]
fn duplicate_large_bigint_spellings_report_unreachable() {
    for (label, first, second) in [
        (
            "decimal vs hex 2^128",
            "340282366920938463463374607431768211456n",
            "0x100000000000000000000000000000000n",
        ),
        (
            "decimal vs underscored 2^128",
            "340282366920938463463374607431768211456n",
            "340_282_366_920_938_463_463_374_607_431_768_211_456n",
        ),
        (
            "negative decimal vs leading-zero hex -2^128",
            "-340282366920938463463374607431768211456n",
            "-0x0001_0000_0000_0000_0000_0000_0000_0000_0000n",
        ),
        ("zero vs negative zero", "0n", "-0n"),
        ("zero vs binary zero", "0n", "0b0_0n"),
    ] {
        let source = format!(
            "\
module Big exposing (tag)

tag : BigInt -> Int
let tag x =
  match x with
  | {first} -> 0
  | {second} -> 1
  | _ -> 2
"
        );
        let diags = check(&source);
        assert_eq!(diags.len(), 1, "{label}: {diags:?}");
        assert_eq!(diags[0].0, codes::T010, "{label}: {diags:?}");
    }
}

#[test]
fn char_literal_in_value_pattern_is_rejected_for_every_scrutinee_type() {
    for (label, ty, pat_arms) in [
        ("Float", "Float", "| 'a' -> 1\n  | _ -> 2"),
        ("Int", "Int", "| 'a' -> 1\n  | _ -> 2"),
        ("String", "String", "| 'x' -> 1\n  | 'y' -> 2\n  | _ -> 3"),
    ] {
        let source = format!(
            "\
module CharPat exposing (f)

f : {ty} -> Int
let f x =
  match x with
  {pat_arms}
"
        );
        let diags = check(&source);
        assert!(
            !diags.is_empty() && diags.iter().all(|(c, _)| *c == codes::S007),
            "{label}: expected only FLICK-S007, got {diags:?}"
        );
    }

    // Type-level character patterns remain valid.
    let type_level = "\
module CharPat exposing (IsA)

type IsA : Char -> Nat
type let IsA c =
  match c with
  | 'a' -> 1
  | _ -> 0
";
    assert_eq!(check(type_level), Vec::new());
}

#[test]
fn float_patterns_collapse_negative_zero_and_rounding_collisions() {
    for (label, ty, first, second) in [
        ("Float 0.0 vs -0.0", "Float", "0.0", "-0.0"),
        ("Float -0.0 vs 0.0", "Float", "-0.0", "0.0"),
        ("Float 0 vs -0.0", "Float", "0", "-0.0"),
        ("Float32 0.0f32 vs -0.0f32", "Float32", "0.0f32", "-0.0f32"),
        (
            "Float 2^53 vs 2^53 + 1",
            "Float",
            "9007199254740992",
            "9007199254740993",
        ),
        (
            "Float32 2^24 vs 2^24 + 1",
            "Float32",
            "16777216",
            "16777217",
        ),
    ] {
        let source = format!(
            "\
module FloatPat exposing (f)

f : {ty} -> Int
let f x =
  match x with
  | {first} -> 1
  | {second} -> 2
  | _ -> 3
"
        );
        let diags = check(&source);
        assert_eq!(diags.len(), 1, "{label}: {diags:?}");
        assert_eq!(diags[0].0, codes::T010, "{label}: {diags:?}");
    }

    // Distinct floats remain reachable without warnings.
    let distinct = "\
module FloatPat exposing (f)

f : Float -> Int
let f x =
  match x with
  | 0.0 -> 1
  | 1.0 -> 2
  | -1.0 -> 3
  | _ -> 4
";
    assert_eq!(check(distinct), Vec::new());
}
