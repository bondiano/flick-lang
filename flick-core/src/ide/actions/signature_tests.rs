use super::super::tests::{action, applied, main};
use crate::diagnostics::{Diagnostic, Severity};

#[test]
fn add_signature_and_hints_work_on_private_and_local_recursive_functions() {
    let src = "\
module App.Main exposing (use_all)

let add_pair a b = a + b + 1

let rec list_len xs =
  match xs with
  | [] -> 0
  | [_, ...rest] -> 1 + list_len rest

use_all : List Int -> Int
let use_all xs =
  let rec count n = if n == 0 then 0 else count (n - 1)
  add_pair (list_len xs) (count 3)
";
    let (f, text) = main(src);
    let ide = f.ide();
    assert!(
        ide.analysis.diagnostics.iter().all(Diagnostic::unnecessary),
        "{:?}",
        ide.analysis.diagnostics
    );

    let file = f.file("App.Main");
    let hints = ide.inlay_hints(file);
    let hint_texts: Vec<&str> = hints.iter().map(|(_, s)| s.as_str()).collect();
    assert!(
        hint_texts.contains(&": Int -> Int -> Int"),
        "expected private function inlay hint in {hint_texts:?}"
    );
    assert!(
        hint_texts.contains(&": forall (affine a). List a -> Int"),
        "expected private `let rec` inlay hint in {hint_texts:?}"
    );
    assert!(
        hint_texts.contains(&": Int -> Int"),
        "expected local `let rec` inlay hint in {hint_texts:?}"
    );

    let at_add = f.at("App.Main", "add_pair a b", 0);
    let hover = ide.hover(file, at_add).expect("hover on private function");
    assert!(
        hover.0.contains("Int -> Int -> Int"),
        "unexpected hover: {}",
        hover.0
    );
    let add_act = action(&f, at_add, at_add, "add the signature").expect("add signature action");
    let after_add = applied(&text, &add_act);
    assert!(
        after_add.contains("add_pair : Int -> Int -> Int\nlet add_pair a b = a + b + 1"),
        "{after_add}"
    );
    let checked = main(&after_add).0;
    assert!(
        checked
            .ide()
            .analysis
            .diagnostics
            .iter()
            .all(Diagnostic::unnecessary),
        "{:?}",
        checked.ide().analysis.diagnostics
    );

    let at_len = f.at("App.Main", "list_len xs", 0);
    let len_act = action(&f, at_len, at_len, "add the signature").expect("add signature on rec");
    let after_len = applied(&text, &len_act);
    assert!(
        after_len.contains("list_len : forall (affine a). List a -> Int\nlet rec list_len xs ="),
        "{after_len}"
    );
    let checked_len = main(&after_len).0;
    assert!(
        checked_len
            .ide()
            .analysis
            .diagnostics
            .iter()
            .all(Diagnostic::unnecessary),
        "{:?}",
        checked_len.ide().analysis.diagnostics
    );

    let at_count = f.at("App.Main", "count n =", 0);
    let count_act =
        action(&f, at_count, at_count, "add the signature").expect("add signature on local rec");
    let after_count = applied(&text, &count_act);
    assert!(
        after_count.contains("  count : Int -> Int\n  let rec count n ="),
        "{after_count}"
    );
}

#[test]
fn add_signature_does_not_duplicate_t004_fix_on_exported_functions_with_params() {
    let src = "module App.Main exposing (pub_add)\n\nlet pub_add a b = a + b + 1\n";
    let (f, _) = main(src);
    assert!(
        f.ide()
            .analysis
            .diagnostics
            .iter()
            .any(|d| d.code.to_string() == "FLICK-T004"
                && d.severity == Severity::Error
                && d.fixes.iter().any(|fix| !fix.edits.is_empty()))
    );
    let at = f.at("App.Main", "pub_add a b", 0);
    assert!(
        action(&f, at, at, "add the signature").is_none(),
        "exported function with params should rely on its FLICK-T004 quick fix"
    );
}

#[test]
fn add_signature_is_withheld_when_body_has_type_errors() {
    let src = "\
module App.Main exposing (broken_pub)

let broken_pub x = x + \"a\"

let broken_priv x = x + \"a\"
";
    let (f, _) = main(src);
    let at_pub = f.at("App.Main", "broken_pub x", 0);
    let at_priv = f.at("App.Main", "broken_priv x", 0);
    assert!(
        action(&f, at_pub, at_pub, "add the signature").is_none(),
        "exported binding with a type error must not offer a bogus signature"
    );
    assert!(
        action(&f, at_priv, at_priv, "add the signature").is_none(),
        "private binding with a type error must not offer a bogus signature"
    );
}
