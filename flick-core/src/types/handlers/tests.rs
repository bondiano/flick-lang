use crate::diagnostics::{Diagnostic, Edit, Severity, apply_fixes, codes};
use crate::source::SourceMap;

fn check_source(src: &str) -> Vec<Diagnostic> {
    let mut sources = SourceMap::default();
    let file = sources.add("MultiError.fl", src);
    crate::check(&sources, file)
}

#[test]
fn catch_fail_inside_or_pattern_offers_targeted_fix() {
    let src = "module App.Main exposing (..)

type error NotFound = NotFound String
type error Timeout = Timeout

f : Bool ->{; NotFound, Timeout} Int
let f b = if b then Fail.fail (NotFound \"a\") else Fail.fail Timeout

g : Bool ->{} Int
let g b =
  f b catch
  | NotFound _ | Fail.fail Timeout -> 0
";
    let diags = check_source(src);
    let e007: Vec<_> = diags.iter().filter(|d| d.code == codes::E007).collect();
    assert_eq!(e007.len(), 1, "expected one E007: {diags:?}");
    assert!(
        !diags.iter().any(|d| d.code == codes::E002),
        "should not cascade E002: {diags:?}"
    );
    let edits: Vec<&[Edit]> = e007
        .iter()
        .flat_map(|d| d.fixes.iter().map(|f| f.edits.as_slice()))
        .collect();
    assert_eq!(edits.len(), 1);
    let fixed = apply_fixes(src, edits);
    assert!(
        fixed.contains("| NotFound _ | Timeout -> 0"),
        "unexpected fixed text:\n{fixed}"
    );
    let after = check_source(&fixed);
    assert!(
        after.iter().all(|d| d.severity != Severity::Error),
        "fixed code should check cleanly: {after:?}"
    );
}

#[test]
fn multi_error_or_pattern_unifies_binders_and_subtracts_rows() {
    let src = "module App.Main exposing (..)

type error A = A String
type error B = B String
type error C = C String

work : Int ->{; A, B, C} String
let work n =
  if n == 0 then Fail.fail (A \"a\")
  else if n == 1 then Fail.fail (B \"b\")
  else Fail.fail (C \"c\")

handled : Int ->{} String
let handled n =
  try work n with
  | A msg | Fail.fail (B msg) | C msg -> msg
";
    let diags = check_source(src);
    assert!(diags.is_empty(), "expected clean check, got: {diags:?}");
}
