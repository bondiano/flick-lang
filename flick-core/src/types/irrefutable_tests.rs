use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::source::SourceMap;
use crate::types::lint_tests::check_allowing_let_assert;

const HEAD: &str = "module Probe exposing (f)\n\n";

fn check(text: &str) -> Vec<Diagnostic> {
    let mut sources = SourceMap::default();
    let file = sources.add("Probe.fl", text.to_owned());
    crate::check(&sources, file)
}

/// `text` after the fix titled `title` of its `FLICK-T009`.
fn fixed(text: &str, title: &str) -> String {
    let diagnostics = check(text);
    let fix = diagnostics
        .iter()
        .filter(|d| d.code.to_string() == "FLICK-T009")
        .flat_map(|d| &d.fixes)
        .find(|f| f.message == title)
        .unwrap_or_else(|| panic!("no fix {title:?} in {diagnostics:?}"));
    let mut out = text.to_owned();
    for edit in fix.edits.iter().rev() {
        out.replace_range(
            edit.span.start as usize..edit.span.end as usize,
            &edit.replacement,
        );
    }
    out
}

/// Fixes `body` with `title` and checks that the result compiles.
fn assert_fix(body: &str, title: &str, want: &str) {
    let text = format!("{HEAD}{body}");
    let diagnostics = check(&text);
    assert!(
        diagnostics
            .iter()
            .any(|d| d.code == codes::T009 && d.severity == Severity::Error),
        "{diagnostics:?}"
    );
    let out = fixed(&text, title);
    assert_eq!(out, format!("{HEAD}{want}"));
    let errors: Vec<_> = check(&out)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_list_let_becomes_a_match_over_the_rest_of_its_block() {
    assert_fix(
        "f : List Float -> Float\nlet f xs =\n  let [x, y] = xs\n  let s = x + y\n\n  s * 2\n",
        "use `match`",
        "f : List Float -> Float\nlet f xs =\n  match xs with\n  | [x, y] ->\n    let s = x + y\n\n    s * 2\n  | _ -> todo\n",
    );
    assert_fix(
        "f : List Float -> Float\nlet f xs =\n  let [x, ...rest] = xs // head\n  x\n",
        "use `match`",
        "f : List Float -> Float\nlet f xs =\n  match xs with\n  | [x, ...rest] -> // head\n    x\n  | [] -> todo\n",
    );
}

#[test]
fn constructor_and_record_lets_get_the_missing_arms() {
    assert_fix(
        "f : Option Float -> Float\nlet f value =\n  let Some n = value\n  n\n",
        "use `match`",
        "f : Option Float -> Float\nlet f value =\n  match value with\n  | Some n ->\n    n\n  | None -> todo\n",
    );
    assert_fix(
        "f : { label : String; size : Float } -> Float\nlet f r =\n  let { label = \"big\"; size } = r\n  size\n",
        "use `match`",
        "f : { label : String; size : Float } -> Float\nlet f r =\n  match r with\n  | { label = \"big\"; size } ->\n    size\n  | _ -> todo\n",
    );
}

#[test]
fn a_list_literal_let_can_become_a_tuple() {
    assert_fix(
        "f : Float\nlet f =\n  let [x, y] = [1, 2]\n  x + y\n",
        "use a tuple",
        "f : Float\nlet f =\n  let (x, y) = (1, 2)\n  x + y\n",
    );
}

#[test]
fn a_refutable_let_never_suggests_a_runtime_assertion() {
    let text = format!("{HEAD}f : List Float -> Float\nlet f xs =\n  let [x, ..._] = xs\n  x\n");
    for diagnostics in [check(&text), check_allowing_let_assert(&text)] {
        let d = diagnostics
            .iter()
            .find(|d| d.code == codes::T009)
            .expect("T009");
        assert_eq!(
            d.fixes
                .iter()
                .map(|f| f.message.as_str())
                .collect::<Vec<_>>(),
            ["use `match`"]
        );
    }
}

#[test]
fn an_assert_that_cannot_fail_becomes_a_let() {
    for suffix in ["", " as \"bad pair\""] {
        let text = format!(
            "{HEAD}f : (Float, Float) -> Float\nlet f pair =\n  let assert (a, b) = pair{suffix}\n  a + b\n"
        );
        for (diagnostics, code, severity) in [
            (check(&text), codes::T027, Severity::Error),
            (
                check_allowing_let_assert(&text),
                codes::T025,
                Severity::Warning,
            ),
        ] {
            let d = diagnostics
                .iter()
                .find(|d| d.code == code)
                .expect("assert diagnostic");
            assert_eq!(d.severity, severity);
            assert_eq!(d.fixes[0].message, "use `let`");
            let mut out = text.clone();
            for edit in d.fixes[0].edits.iter().rev() {
                out.replace_range(
                    edit.span.start as usize..edit.span.end as usize,
                    &edit.replacement,
                );
            }
            assert_eq!(
                out,
                format!(
                    "{HEAD}f : (Float, Float) -> Float\nlet f pair =\n  let (a, b) = pair\n  a + b\n"
                )
            );
            assert!(check(&out).is_empty());
        }
    }
}

#[test]
fn no_match_fix_without_a_rest_of_the_block() {
    let text = format!("{HEAD}f : Option Float -> Float\nlet f (Some n) = n\n");
    let fixes: Vec<_> = check(&text).into_iter().flat_map(|d| d.fixes).collect();
    assert!(
        fixes.iter().all(|f| f.message != "use `match`"),
        "{fixes:?}"
    );
}

#[test]
fn irrefutable_let_else_warns_without_safe_fix_and_stays_monomorphic() {
    let text =
        format!("{HEAD}f : (Int, Int) -> Int\nlet f pair =\n  let (a, b) = pair else 0\n  a + b\n");
    let diagnostics = check(&text);
    let warning = diagnostics
        .iter()
        .find(|d| d.code == codes::T010 && d.severity == Severity::Warning)
        .unwrap_or_else(|| panic!("expected T010 warning, got {diagnostics:?}"));
    assert!(
        warning.fixes.iter().all(|fix| !fix.safe),
        "irrefutable let-else must never attach a safe auto-fix: {:?}",
        warning.fixes
    );
    // Even an irrefutable single-variable `let-else` remains monomorphic (like `match`).
    let poly = format!(
        "{HEAD}f : Unit -> (Int, String)\nlet f () =\n  let id = fun x -> x else (0, \"\")\n  (id 1, id \"a\")\n"
    );
    let poly_diags = check(&poly);
    assert!(
        poly_diags
            .iter()
            .any(|d| d.code == codes::T003 && d.severity == Severity::Error),
        "expected monomorphic T003 on irrefutable single-var let-else, got {poly_diags:?}"
    );
    // Refutable ordinary `let` also must not claim a safe auto-fix to `let-else`.
    let refutable = format!("{HEAD}f : Option Int -> Int\nlet f m =\n  let Some n = m\n  n\n");
    let ref_diags = check(&refutable);
    assert!(
        ref_diags
            .iter()
            .filter(|d| d.code == codes::T009)
            .flat_map(|d| &d.fixes)
            .all(|fix| !fix.safe),
        "refutable let must not have a safe fix-all: {ref_diags:?}"
    );
    // `?` inside `let-else` initializer, fallback, and remainder targets the enclosing Option function.
    let question = format!(
        "{HEAD}f : Option (Option Int) -> Option Int -> Option Int\nlet f m backup =\n  let Some inner = m else Some (backup? + 1)\n  let Some n = Some inner? else None\n  Some (n + 1)\n"
    );
    let q_diags = check(&question);
    assert!(
        q_diags.is_empty(),
        "expected `?` in let-else to typecheck cleanly, got {q_diags:?}"
    );
}
