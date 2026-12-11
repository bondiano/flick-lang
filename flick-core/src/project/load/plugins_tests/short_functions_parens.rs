//! Parenthesization of `[lint] short-functions` (FLICK-T097) rewrites by
//! syntactic position: call arguments and heads keep parentheses around
//! partial applications and application holes, while blocks, outer parens,
//! and looser binary/pipe positions omit redundant ones.

use super::short_functions::{CALLED, HEAD, fixed, reports, run};
use crate::diagnostics::Severity;
use crate::fmt::canonical;
use crate::types::ShortFunctions;

#[test]
fn parentheses_follow_the_rewritten_forms_position() {
    for (written, want) in [
        // Issue #1848: numbered placeholder in argument position keeps parens around `f _ a`
        (
            "count : List Int -> List Int -> Int\nlet count allowed xs = List.length (List.filter (List.contains _1 allowed) xs) + 1\n",
            "count : List Int -> List Int -> Int\nlet count allowed xs = List.length (List.filter (List.contains _ allowed) xs) + 1\n",
        ),
        // Imported function in argument position keeps the hole and parens
        (
            "f : List (Option Int) -> List Int\nlet f xs = List.map (Option.with_default 0 _1) xs\n",
            "f : List (Option Int) -> List Int\nlet f xs = List.map (Option.with_default 0 _) xs\n",
        ),
        // Same-module numbered section -> partial application keeps parens in argument position
        (
            "f : List Int -> List Int\nlet f xs = List.map (add 1 _1) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map (add 1) xs\n",
        ),
        // Head of an application needs parens for both application hole and partial application
        (
            "f : Int -> Int\nlet f x = (add _1 1) x\n",
            "f : Int -> Int\nlet f x = (add _ 1) x\n",
        ),
        (
            "f : Int -> Int\nlet f x = (add 1 _1) x\n",
            "f : Int -> Int\nlet f x = (add 1) x\n",
        ),
        (
            "f : Int -> Int\nlet f x = (fun n -> add 1 n) x\n",
            "f : Int -> Int\nlet f x = (add 1) x\n",
        ),
        (
            "f : Int -> Int\nlet f x = (fun n -> add n 1) x\n",
            "f : Int -> Int\nlet f x = (add _ 1) x\n",
        ),
        // A callee starting with `(` still needs outer parens around the application
        (
            "f : List Int -> List Int\nlet f xs = List.map (fun x -> (add) 1 x) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map ((add) 1) xs\n",
        ),
        (
            "f : List Int -> List Int\nlet f xs = List.map (fun x -> (add) x 1) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map ((add) _ 1) xs\n",
        ),
        (
            "f : List Int -> List Int\nlet f xs = List.map ((add) _1 1) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map ((add) _ 1) xs\n",
        ),
    ] {
        let (written, want) = (format!("{CALLED}{written}"), format!("{CALLED}{want}"));
        let out = fixed(&written);
        assert_eq!(out, want, "{written}");
        let again = run(&out, ShortFunctions::Require);
        assert!(
            again.iter().all(|d| d.severity != Severity::Error),
            "{out}: {again:?}"
        );
    }
}

#[test]
fn non_tight_positions_omit_redundant_parentheses() {
    for (written, want) in [
        // Block body drops redundant parens
        (
            "f : List Int -> Int -> Bool\nlet f allowed = (List.contains _1 allowed)\n",
            "f : List Int -> Int -> Bool\nlet f allowed = List.contains _ allowed\n",
        ),
        (
            "f : Int -> Int\nlet f = (add 1 _1)\n",
            "f : Int -> Int\nlet f = add 1\n",
        ),
        (
            "f : Int -> Int\nlet f = (fun x -> add 1 x)\n",
            "f : Int -> Int\nlet f = add 1\n",
        ),
        // Outer `ParenExpr` avoids double parens
        (
            "f : List Int -> List Int -> List Int\nlet f allowed xs = List.filter ((List.contains _1 allowed)) xs\n",
            "f : List Int -> List Int -> List Int\nlet f allowed xs = List.filter (List.contains _ allowed) xs\n",
        ),
        (
            "f : List Int -> List Int\nlet f xs = List.map ((add 1 _1)) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map (add 1) xs\n",
        ),
        (
            "f : List Int -> List Int\nlet f xs = List.map ((fun x -> add 1 x)) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map (add 1) xs\n",
        ),
        // Binary / pipe operands bind looser than application, so no extra parens are needed
        (
            "f : List Int -> Int -> Bool\nlet f allowed x = x |> (List.contains _1 allowed)\n",
            "f : List Int -> Int -> Bool\nlet f allowed x = x |> List.contains _ allowed\n",
        ),
        (
            "f : Int -> Int\nlet f = (add _1 1) >> negate\n",
            "f : Int -> Int\nlet f = add _ 1 >> negate\n",
        ),
    ] {
        let (written, want) = (format!("{CALLED}{written}"), format!("{CALLED}{want}"));
        let out = fixed(&written);
        assert_eq!(out, want, "{written}");
        let again = run(&out, ShortFunctions::Require);
        assert!(
            again.iter().all(|d| d.severity != Severity::Error),
            "{out}: {again:?}"
        );
    }
    // Multi-pass settling: an imported function in a top-level section drops
    // its parens on pass 1 (`Option.with_default 0 _`) and its hole on pass 2.
    let imported = format!("{HEAD}f : Option Int -> Int\nlet f = (Option.with_default 0 _1)\n");
    let settled = canonical::canonical(&imported, |text| {
        let diagnostics = reports(text, ShortFunctions::Require);
        let file = diagnostics
            .iter()
            .flat_map(|d| &d.fixes)
            .find_map(|f| f.edits.first())?
            .span
            .file;
        Some((diagnostics, file))
    })
    .expect("settles");
    assert_eq!(
        &settled[HEAD.len()..],
        "f : Option Int -> Int\nlet f = Option.with_default 0\n"
    );
    let after = reports(&settled, ShortFunctions::Require);
    assert!(
        after.iter().all(|d| d.severity != Severity::Error),
        "{settled}: {after:?}"
    );
}

#[test]
fn every_family_in_argument_position_rechecks_cleanly() {
    for (written, want) in [
        (
            "f : List Int -> List Int\nlet f xs = List.map (negate _1) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map negate xs\n",
        ),
        (
            "f : List Int -> List Int\nlet f xs = List.map (fun x -> x) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map identity xs\n",
        ),
        (
            "f : List Item -> List Float\nlet f items = List.map (_1.price) items\n",
            "f : List Item -> List Float\nlet f items = List.map .price items\n",
        ),
        (
            "f : List Int -> Int\nlet f xs = List.fold_left (_1 + _2) 0 xs\n",
            "f : List Int -> Int\nlet f xs = List.fold_left (+) 0 xs\n",
        ),
        (
            "f : List Bool -> List Bool\nlet f bs = List.map (not _1) bs\n",
            "f : List Bool -> List Bool\nlet f bs = List.map not bs\n",
        ),
        (
            "f : List Int -> List Int\nlet f xs = List.map (_1 * 2) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map (* 2) xs\n",
        ),
        (
            "f : List Item -> List Float\nlet f items = List.map (_1.price * 0.9) items\n",
            "f : List Item -> List Float\nlet f items = List.map (_.price * 0.9) items\n",
        ),
        (
            "f : List Item -> List Float\nlet f items = List.map (.price >> (* 0.9)) items\n",
            "f : List Item -> List Float\nlet f items = List.map (_.price * 0.9) items\n",
        ),
        (
            "f : List Int -> List Int\nlet f xs = List.map (fun x -> x * x) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map (_1 * _1) xs\n",
        ),
    ] {
        let (written, want) = (format!("{CALLED}{written}"), format!("{CALLED}{want}"));
        let out = fixed(&written);
        assert_eq!(out, want, "{written}");
        let again = run(&out, ShortFunctions::Require);
        assert!(
            again.iter().all(|d| d.severity != Severity::Error),
            "{out}: {again:?}"
        );
    }
}
