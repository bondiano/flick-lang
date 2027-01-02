//! Helpers for the tests of the lints and their fixes.

use crate::diagnostics::{Code, Diagnostic, Severity};
pub(crate) use crate::project::check_allowing_let_assert;
use crate::source::SourceMap;

pub const HEAD: &str = "module Probe exposing (..)\n\n";

pub fn check(text: &str) -> Vec<Diagnostic> {
    let mut sources = SourceMap::default();
    let file = sources.add("Probe.fl", text.to_owned());
    crate::check(&sources, file)
}

/// `text` after the fixes of its diagnostics coded `code`, if any.
pub fn fixed(text: &str, code: &str) -> Option<String> {
    let diagnostics = check(text);
    let mut edits: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.code.to_string() == code)
        .flat_map(|d| d.fixes.iter().flat_map(|f| &f.edits))
        .collect();
    if edits.is_empty() {
        return None;
    }
    edits.sort_by_key(|e| e.span.start);
    let mut out = text.to_owned();
    for edit in edits.iter().rev() {
        out.replace_range(
            edit.span.start as usize..edit.span.end as usize,
            &edit.replacement,
        );
    }
    Some(out)
}

/// Fixes the `code` diagnostics of `body` and checks the result compiles.
pub fn assert_fix(body: &str, code: &str, want: &str) {
    assert_fix_allowing(body, code, want, &[]);
}

/// [`assert_fix`], allowing the errors coded `allowed` in the result.
pub fn assert_fix_allowing(body: &str, code: &str, want: &str, allowed: &[Code]) {
    let text = format!("{HEAD}{body}");
    let out = fixed(&text, code).unwrap_or_else(|| panic!("no {code} fix"));
    assert_eq!(out, format!("{HEAD}{want}"));
    let errors: Vec<_> = check(&out)
        .into_iter()
        .filter(|d| d.severity == Severity::Error && !allowed.contains(&d.code))
        .collect();
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn syntax_recovery_does_not_depend_on_optional_fix_text() {
    use crate::diagnostics::codes::{self, Area};
    let diagnostics = check("module Probe exposing (..)\nlet f () = missing\nlet broken = )\n");
    assert!(
        diagnostics.iter().any(|d| d.code.area == Area::Syntax),
        "{diagnostics:?}"
    );
    assert!(
        diagnostics.iter().any(|d| d.code == codes::T001),
        "{diagnostics:?}"
    );
    assert!(
        !diagnostics.iter().any(|d| d.code == codes::T004),
        "{diagnostics:?}"
    );
}

#[test]
fn missing_block_result_keeps_the_binding_and_its_comment() {
    use crate::diagnostics::codes;

    for binding in ["let _n = 1", "let Some _n = x else 0"] {
        let body = format!("f : Option Int -> Int\r\nlet f x =\r\n  {binding} // keep\r\n");
        assert_fix_allowing(
            &body,
            "FLICK-T019",
            &format!("{body}  todo\r\n"),
            &[codes::T022],
        );
    }
    // A one-line body has no statement indentation to continue.
    let inline = format!("{HEAD}f : Int\nlet f = let _n = 1\n");
    assert!(check(&inline).iter().any(|d| d.code == codes::T019));
    assert!(fixed(&inline, "FLICK-T019").is_none());
}

#[test]
fn an_unused_mutable_write_does_not_get_a_binder_only_rename() {
    let text =
        format!("{HEAD}f : Unit -> Unit\nlet f () =\n  let mut value = 0\n  value = 1\n  ()\n");
    let diagnostics = check(&text);
    let warning = diagnostics
        .iter()
        .find(|d| d.code.to_string() == "FLICK-R013")
        .expect("unused write warning");
    assert!(
        warning.fixes.is_empty(),
        "rename must also rename assignment targets"
    );
}

#[test]
fn a_for_clause_binding_does_not_get_an_invalid_mut_fix() {
    let text = format!(
        "{HEAD}f : List Int -> Unit\nlet f xs = for {{ n <- xs; let x = n }} do x = x + 1\n"
    );
    let diagnostics = check(&text);
    let error = diagnostics
        .iter()
        .find(|d| d.code.to_string() == "FLICK-T069")
        .expect("immutable assignment");
    assert!(
        error.fixes.is_empty(),
        "let mut is not valid in a for clause"
    );
}

#[test]
fn a_do_binding_does_not_get_an_invalid_mut_fix() {
    let text = format!(
        "{HEAD}f : Int -> Option Unit\nlet f n = do {{ let x = n; pure (if n > 0 then x = x + 1) }}\n"
    );
    let diagnostics = check(&text);
    let error = diagnostics
        .iter()
        .find(|d| d.code.to_string() == "FLICK-T069")
        .expect("immutable assignment");
    assert!(
        error.fixes.is_empty(),
        "let mut is not valid directly in do"
    );
}

#[test]
fn an_outer_binding_does_not_get_a_mut_fix_across_a_capture_barrier() {
    for body in [
        "f : Int -> Int\nlet f n =\n  let x = n\n  let bump () = x = n + 1\n  bump ()\n  x\n",
        "f : List Int -> List Unit\nlet f ns =\n  let x = 0\n  [for n <- ns yield (if n > 0 then x = n)]\n",
    ] {
        let diagnostics = check(&format!("{HEAD}{body}"));
        let error = diagnostics
            .iter()
            .find(|d| d.code.to_string() == "FLICK-T069")
            .unwrap_or_else(|| panic!("immutable assignment in {body}: {diagnostics:?}"));
        assert!(error.fixes.is_empty(), "mut would cross a capture barrier");
    }
}
