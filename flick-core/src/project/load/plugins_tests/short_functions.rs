//! `[lint] short-functions` (FLICK-T097): a `fun` or a section with a
//! shorter equivalent form, fixed to that form, which checks again with no
//! report left.

use std::path::PathBuf;

use super::{check, host, library};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::source::SourceMap;
use crate::types::{ShortFunctions, Thresholds};

const HEAD: &str =
    "module App.Main exposing (..)\n\ntype alias Item = { price : Float; name : String }\n\n";

fn run(body: &str, level: ShortFunctions) -> Vec<Diagnostic> {
    let source = format!("{HEAD}{body}");
    let mut sources = SourceMap::default();
    let mut project = library(&mut sources);
    project.config.thresholds = Thresholds {
        short_functions: level,
        ..Thresholds::default()
    };
    check(
        &host(&source),
        &mut sources,
        Some(&project),
        &[PathBuf::from("/p/src/App/Main.fl")],
    )
}

/// `body` after the fixes of its T097 reports.
fn fixed(body: &str) -> String {
    let diagnostics = run(body, ShortFunctions::Require);
    let mut edits: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.code == codes::T097)
        .inspect(|d| assert_eq!(d.severity, Severity::Error))
        .flat_map(|d| d.fixes.iter().filter(|f| f.safe).flat_map(|f| &f.edits))
        .collect();
    edits.sort_by_key(|e| e.span.start);
    let mut out = format!("{HEAD}{body}");
    for edit in edits.iter().rev() {
        out.replace_range(
            edit.span.start as usize..edit.span.end as usize,
            &edit.replacement,
        );
    }
    out[HEAD.len()..].to_owned()
}

#[test]
fn each_family_is_fixed_to_its_shortest_form() {
    for (written, want) in [
        (
            "f : Item -> Float\nlet f = fun item -> item.price\n",
            "f : Item -> Float\nlet f = .price\n",
        ),
        (
            "f : Item -> String\nlet f = (_.name)\n",
            "f : Item -> String\nlet f = .name\n",
        ),
        (
            "f : Int -> Int -> Int\nlet f = fun a b -> a + b\n",
            "f : Int -> Int -> Int\nlet f = (+)\n",
        ),
        (
            "f : Int -> Int -> Int\nlet f = (_1 + _2)\n",
            "f : Int -> Int -> Int\nlet f = (+)\n",
        ),
        (
            "f : Int -> Int\nlet f = fun x -> x * 2\n",
            "f : Int -> Int\nlet f = (* 2)\n",
        ),
        (
            "f : Float -> Float\nlet f = fun x -> 10.0 / x\n",
            "f : Float -> Float\nlet f = (10.0 /)\n",
        ),
        (
            "f : Int -> Int\nlet f = (_1 + 10)\n",
            "f : Int -> Int\nlet f = (+ 10)\n",
        ),
        (
            "f : Int -> Int\nlet f = fun x -> x - 10\n",
            "f : Int -> Int\nlet f = (_ - 10)\n",
        ),
        (
            "f : Item -> Float\nlet f = fun p -> p.price * 0.9\n",
            "f : Item -> Float\nlet f = (_.price * 0.9)\n",
        ),
        (
            "f : Item -> Float\nlet f = (_1.price * 0.9)\n",
            "f : Item -> Float\nlet f = (_.price * 0.9)\n",
        ),
        (
            "f : Int -> Int -> Int\nlet f = fun a b -> b - a\n",
            "f : Int -> Int -> Int\nlet f = (_2 - _1)\n",
        ),
        (
            "f : Int -> Int\nlet f = fun x -> x * x\n",
            "f : Int -> Int\nlet f = (_1 * _1)\n",
        ),
        (
            "f : Int -> (Int, Int)\nlet f = fun x -> (x, 0)\n",
            "f : Int -> (Int, Int)\nlet f = (_, 0)\n",
        ),
        (
            "f : List Int -> List Int\nlet f xs = List.map (fun x -> x * 2) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map (* 2) xs\n",
        ),
    ] {
        let out = fixed(written);
        assert_eq!(out, want, "{written}");
        // the fixed source checks clean, with nothing shorter left
        let again = run(&out, ShortFunctions::Require);
        assert!(
            again.iter().all(|d| d.severity != Severity::Error),
            "{out}: {again:?}"
        );
    }
}

#[test]
fn what_would_change_a_binding_an_owner_or_a_comment_is_kept() {
    for kept in [
        "f : Int -> Int -> Int\nlet f = (_2 - _1)\n",
        "f : Int -> Int\nlet f = (_ - 10)\n",
        "f : Int -> Int\nlet f = fun x -> Int.abs (x + 1)\n",
        "f : (Int, Int) -> Int\nlet f = fun (a, b) -> a + b\n",
        "f : Int -> Int\nlet f = fun x -> (fun x -> x) x + 1\n",
        "f : Int -> Int\nlet f = fun x -> x /* why */ + 1\n",
        "f : Int -> Int\nlet f = fun x -> 1\n",
        "f : Int -> Int\nlet f = fun x -> x\n",
        "f : Int -> Lazy Int\nlet f = fun x -> lazy (x + 1)\n",
    ] {
        let reports = run(kept, ShortFunctions::Require);
        assert!(
            reports.iter().all(|d| d.code != codes::T097),
            "{kept}: {reports:?}"
        );
    }
}

#[test]
fn the_level_sets_the_severity() {
    let body = "f : Int -> Int\nlet f = fun x -> x * 2\n";
    let count = |level| {
        run(body, level)
            .iter()
            .filter(|d| d.code == codes::T097)
            .map(|d| d.severity)
            .collect::<Vec<_>>()
    };
    assert_eq!(count(ShortFunctions::Require), [Severity::Error]);
    assert_eq!(count(ShortFunctions::Warn), [Severity::Warning]);
    assert!(count(ShortFunctions::Off).is_empty());
}
