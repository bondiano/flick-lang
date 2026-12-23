use super::super::tests::{action, applied, main};
use crate::diagnostics::Severity;

const HEAD: &str = "module App.Main exposing (..)\n\nkeep : a -> a\nlet keep y = y\n\nf : Option (Option Int) -> Int\nlet f x =\n  match x with\n  | ";
const TITLE: &str = "Collapse nested match";

fn rewrite(source: &str, at: &str, expected: &str) {
    let (f, text) = main(source);
    let offset = f.at("App.Main", at, 0);
    let change = action(&f, offset, offset, TITLE)
        .unwrap_or_else(|| panic!("no collapse on {at}: {:?}", f.ide().analysis.diagnostics));
    assert_eq!(change.kind, "refactor.rewrite");
    assert_eq!(applied(&text, &change), expected);
    let (checked, _) = main(expected);
    let diagnostics = &checked.ide().analysis.diagnostics;
    assert!(
        diagnostics.iter().all(|d| d.severity != Severity::Error),
        "{diagnostics:?}"
    );
}

#[test]
fn collapse_preserves_the_outer_call_guards_and_order() {
    let head = HEAD.replace("match x with", "match keep x with");
    let source = format!(
        "{head}Some item ->\n    match item with\n    | Some n when n > 0 -> n\n    | Some _ -> -1\n    | None -> 0\n  | None -> -2\n"
    );
    let expected = format!(
        "{head}Some (Some n) when n > 0 -> n\n  | Some (Some _) -> -1\n  | Some None -> 0\n  | None -> -2\n"
    );
    for at in ["match keep", "Some item", "match item"] {
        rewrite(&source, at, &expected);
    }
}

#[test]
fn collapse_keeps_referenced_payloads_and_reindents_block_bodies() {
    let source = format!(
        "{HEAD}None -> 0\n  | Some item ->\n    match item with\n    | Some n ->\n      let chosen = item\n      if chosen == None then 0 else n\n    | None -> -1\n"
    );
    let expected = format!(
        "{HEAD}None -> 0\n  | Some (Some n as item) ->\n    let chosen = item\n    if chosen == None then 0 else n\n  | Some None -> -1\n"
    );
    rewrite(&source, "match item", &expected);
}

#[test]
fn collapse_handles_inline_arms_and_shadowing() {
    let source = format!(
        "{HEAD}Some item -> (match item with | Some item -> item | None -> 0)\n  | None -> 1\n"
    );
    let expected = format!("{HEAD}Some (Some item) -> item\n  | Some None -> 0\n  | None -> 1\n");
    rewrite(&source, "match item", &expected);
}

#[test]
fn collapse_refuses_unsafe_or_incomplete_rewrites() {
    for arms in [
        "Some item when item == None ->\n    match item with\n    | Some n -> n\n    | None -> 0",
        "Some item ->\n    match keep item with\n    | Some n -> n\n    | None -> 0",
        "Some item ->\n    let other = item\n    match other with\n    | Some n -> n\n    | None -> 0",
        "Some item ->\n    match item with\n    | Some n -> n",
        "Some item ->\n    // keep comment\n    match item with\n    | Some n -> n\n    | None -> 0",
        "Some item ->\n    match x with\n    | Some _ -> 1\n    | None -> 0",
    ] {
        let source = format!("{HEAD}{arms}\n  | None -> 2\n");
        let (f, _) = main(&source);
        let cursor = f.at("App.Main", "Some item", 0);
        assert!(action(&f, cursor, cursor, TITLE).is_none(), "{source}");
    }
}

#[test]
fn collapse_preserves_tuple_binding_identity_and_crlf() {
    let source = "module App.Main exposing (..)\n\nf : (Option Int, Int) -> Int\nlet f pair =\n  match pair with\n  | (item, fallback) ->\n    match item with\n    | Some fallback -> fallback\n    | None -> fallback\n";
    let expected = "module App.Main exposing (..)\n\nf : (Option Int, Int) -> Int\nlet f pair =\n  match pair with\n  | (Some fallback, _) -> fallback\n  | (None, fallback) -> fallback\n";
    rewrite(
        &source.replace('\n', "\r\n"),
        "match item",
        &expected.replace('\n', "\r\n"),
    );
}

#[test]
fn collapse_reorders_only_the_matching_of_bound_values() {
    let source = "module App.Main exposing (..)\n\nf : (Bool, Bool) -> Int\nlet f pair =\n  match pair with\n  | (a, b) ->\n    match (b, a) with\n    | (false, true) -> 1\n    | _ -> 0\n";
    let expected = "module App.Main exposing (..)\n\nf : (Bool, Bool) -> Int\nlet f pair =\n  match pair with\n  | (true, false) -> 1\n  | (_, _) -> 0\n";
    rewrite(source, "match (b", expected);
}

#[test]
fn collapse_tolerates_unrelated_errors_and_keeps_body_comments() {
    let source = format!(
        "{HEAD}Some item ->\n    match item with\n    | Some n -> /* keep */ n\n    | None -> 0\n  | None -> 1\n\nunfinished : Int\nlet unfinished = missing\n"
    );
    let (f, _) = main(&source);
    let at = f.at("App.Main", "match item", 0);
    let change = action(&f, at, at, TITLE).expect("only the other definition fails");
    let actual = applied(&source, &change);
    assert_eq!(
        actual,
        format!(
            "{HEAD}Some (Some n) -> /* keep */ n\n  | Some None -> 0\n  | None -> 1\n\nunfinished : Int\nlet unfinished = missing\n"
        )
    );
}
