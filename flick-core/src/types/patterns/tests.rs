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
