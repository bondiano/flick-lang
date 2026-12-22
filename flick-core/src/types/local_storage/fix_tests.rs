//! Regression tests for the safe `FLICK-E001` fix that wraps a pure
//! function's body in `mut { … }` (`#2197`).

use std::fs;
use std::path::PathBuf;

use crate::diagnostics::{Diagnostic, Severity, apply_fixes, codes};
use crate::source::{FileId, SourceMap};

fn check_source(text: &str) -> (SourceMap, FileId, Vec<Diagnostic>) {
    let mut sources = SourceMap::default();
    let file = sources.add("Probe.fl", text.to_owned());
    let diagnostics = crate::check(&sources, file);
    (sources, file, diagnostics)
}

fn line_of(text: &str, offset: u32) -> usize {
    text[..offset as usize].matches('\n').count() + 1
}

/// Returns diagnostics whose span falls inside the `let <name>` declaration
/// (from its signature/declaration line up to the next blank line or EOF).
fn e001s_in<'a>(text: &str, diags: &'a [Diagnostic], header: &str) -> Vec<&'a Diagnostic> {
    let start = text
        .find(header)
        .unwrap_or_else(|| panic!("missing `{header}` in fixture"));
    let end = text[start..]
        .find("\n\n")
        .map_or(text.len(), |rel| start + rel);
    diags
        .iter()
        .filter(|d| {
            d.code == codes::E001
                && d.span
                    .is_some_and(|s| (s.start as usize) >= start && (s.end as usize) <= end)
        })
        .collect()
}

fn has_mut_safe_fix(d: &Diagnostic) -> bool {
    d.fixes
        .iter()
        .any(|f| f.safe && f.message.contains("`mut` block") && !f.edits.is_empty())
}

#[test]
fn inferred_study_corpus_accepts_only_sound_pure_signature_cases() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/check/fail/regions/implicit/inferred.fl");
    let text = fs::read_to_string(&path).expect("read inferred.fl");
    let (_, _, diags) = check_source(&text);

    // Accepted by R1 + safe verification: every E001 inside carries a safe mut-block fix.
    for header in [
        "answer : Unit -> Int",
        "local_total : Int -> Int",
        "nested : Unit -> Int",
        "merged : Unit -> Int",
        "capped : Int -> Int",
        "snapshot_reader : Int -> (Unit -> Int)",
    ] {
        let found = e001s_in(&text, &diags, header);
        assert!(
            !found.is_empty(),
            "expected FLICK-E001 diagnostics in `{header}`"
        );
        for d in &found {
            assert!(
                has_mut_safe_fix(d),
                "expected safe `mut` block fix for `{header}` at line {}, got {d:?}",
                line_of(&text, d.span.expect("span").start),
            );
        }
    }

    // Declined cases: never offer a safe `mut` block fix.
    for header in [
        "bumped : List Int -> List Int",
        "offsets : List Int -> List Int",
        "record_into : Ref Int ->{State} Int",
        "make_reader : Unit -> (Unit -> Int)",
        "capped_uncaught : Int -> Int",
        "peek : Ref Int -> Int",
    ] {
        let found = e001s_in(&text, &diags, header);
        assert!(
            !found.is_empty(),
            "expected FLICK-E001 diagnostics in `{header}`"
        );
        for d in &found {
            assert!(
                !has_mut_safe_fix(d),
                "unexpected safe `mut` block fix for declined `{header}` at line {}: {d:?}",
                line_of(&text, d.span.expect("span").start),
            );
        }
    }

    // Unsigned top-level function: no safe `mut` block fix.
    let fresh_start = text.find("let fresh_top () =").expect("fresh_top");
    assert!(
        !diags.iter().any(|d| {
            d.span.is_some_and(|s| s.start as usize >= fresh_start) && has_mut_safe_fix(d)
        }),
        "fresh_top must not get a mut block fix"
    );
}

#[test]
fn applying_safe_fix_matches_explicit_form_and_checks_cleanly() {
    let source = "\
module App.Main exposing (..)

type alias Counter = { mut value : Int }
type error Full = Full Int

counter : Int ->{mut s} Local s Counter
let counter value = { value }

increment : Local s Counter ->{mut s} Unit
let increment c = c.value = c.value + 1

bump : Local s Counter ->{mut s; Full} Unit
let bump c = if c.value >= 3 then Fail.fail (Full c.value) else c.value = c.value + 1

answer : Unit -> Int
let answer () =
  let c = counter 41
  increment c
  c.value

local_total : Int -> Int
let local_total n =
  let fresh () =
    let c = counter n
    increment c
    c.value
  fresh () + fresh ()

nested : Unit -> Int
let nested () =
  let o = counter 1
  let inner_total =
    let i = counter 10
    increment i
    i.value
  increment o
  o.value + inner_total

merged : Unit -> Int
let merged () =
  let cells = Local.Array.make 2 (counter 0)
  let fresh = counter 5
  try
    Local.Array.set cells 1 fresh
    increment fresh
    let got = Local.Array.get cells 1
    got.value
  with
  | Local.Array.IndexError _ -> -1

capped : Int -> Int
let capped start =
  let c = counter start
  try bump c with
  | Full n -> c.value = n * 10
  c.value

snapshot_reader : Int -> (Unit -> Int)
let snapshot_reader n =
  let c = counter n
  increment c
  let v = c.value
  fun () -> v

one_line : Int -> Int
let one_line n = (counter n).value

outer_with_signed_helper : Int -> Int
let outer_with_signed_helper n =
  helper : Unit -> Int
  let helper () =
    let c = counter n
    increment c
    c.value
  helper () + helper ()
";
    let (_, _, diags) = check_source(source);
    let fixes: Vec<_> = diags
        .iter()
        .filter(|d| d.code == codes::E001)
        .flat_map(|d| &d.fixes)
        .filter(|f| f.safe)
        .map(|f| f.edits.as_slice())
        .collect();
    assert!(!fixes.is_empty(), "expected safe fixes, got {diags:?}");
    let rewritten = apply_fixes(source, fixes);
    assert!(
        rewritten
            .contains("let answer () = mut {\n  let c = counter 41\n  increment c\n  c.value\n}"),
        "unexpected answer rewrite:\n{rewritten}"
    );
    assert!(
        rewritten.contains("let one_line n = mut { (counter n).value }"),
        "unexpected one_line rewrite:\n{rewritten}"
    );
    assert!(
        rewritten.contains(
            "  let helper () = mut {\n    let c = counter n\n    increment c\n    c.value\n  }\n  helper () + helper ()"
        ),
        "expected local signed helper (not outer) wrapped:\n{rewritten}"
    );
    let (_, _, after) = check_source(&rewritten);
    let errs: Vec<_> = after
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(
        errs.is_empty(),
        "expected rewritten module to check cleanly, got {errs:?}\n---\n{rewritten}"
    );
}

#[test]
fn explicit_empty_braces_and_local_arrows_decline_safe_fix() {
    let source = "\
module App.Declined exposing (..)

type alias Counter = { mut value : Int }

counter : Int ->{mut s} Local s Counter
let counter value = { value }

empty_braces : Unit ->{} Int
let empty_braces () =
  let c = counter 1
  c.value

none_braces : Unit ->{none} Int
let none_braces () =
  let c = counter 1
  c.value
";
    let (_, _, diags) = check_source(source);
    assert!(
        !diags.is_empty(),
        "expected diagnostics on empty_braces / none_braces"
    );
    for d in &diags {
        assert!(
            !has_mut_safe_fix(d),
            "must not offer safe `mut` block fix for `->{{}}` or `->{{none}}`: {d:?}"
        );
    }
}
