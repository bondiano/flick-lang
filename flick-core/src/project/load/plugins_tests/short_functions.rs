//! `[lint] short-functions` (FLICK-T097): a `fun` or a section with a
//! shorter equivalent form, fixed to that form, which checks again with no
//! report left.

use std::path::PathBuf;

use super::{check, host, library};
use crate::diagnostics::{Cost, Diagnostic, Safety, Severity, codes};
use crate::source::SourceMap;
use crate::types::{ShortFunctions, Thresholds};

pub(super) const HEAD: &str = "module App.Main exposing (..)\n\nimport Int\nimport List\nimport Option\nimport String\nimport Std.Base exposing (identity)\n\ntype alias Item = { price : Float; name : String }\n\n";

pub(super) fn run(body: &str, level: ShortFunctions) -> Vec<Diagnostic> {
    reports(&format!("{HEAD}{body}"), level)
}

/// The reports on the whole module `source` at `level`.
pub(super) fn reports(source: &str, level: ShortFunctions) -> Vec<Diagnostic> {
    let mut sources = SourceMap::default();
    let mut project = library(&mut sources);
    project.config.thresholds = Thresholds {
        short_functions: level,
        ..Thresholds::default()
    };
    // the heads import more modules than each body names
    project.config.allow = vec![codes::R012];
    check(
        &host(source),
        &mut sources,
        Some(&project),
        &[PathBuf::from("/p/src/App/Main.fl")],
    )
}

/// `body` after the fixes of its T097 reports.
pub(super) fn fixed(body: &str) -> String {
    fix(&format!("{HEAD}{body}"))[HEAD.len()..].to_owned()
}

/// The module `source` after the safe fixes of its T097 reports, each an
/// error under `require`.
pub(super) fn fix(source: &str) -> String {
    let diagnostics = reports(source, ShortFunctions::Require);
    let mut edits: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.code == codes::T097)
        .inspect(|d| assert_eq!(d.severity, Severity::Error))
        .flat_map(|d| d.fixes.iter().filter(|f| f.safe).flat_map(|f| &f.edits))
        .collect();
    edits.sort_by_key(|e| e.span.start);
    let mut out = source.to_owned();
    for edit in edits.iter().rev() {
        out.replace_range(
            edit.span.start as usize..edit.span.end as usize,
            &edit.replacement,
        );
    }
    out
}

#[test]
fn each_family_is_fixed_to_its_shortest_form() {
    for (written, want) in [
        (
            "f : List Item -> List String\nlet f users = List.map (\\user -> user.name) users\n",
            "f : List Item -> List String\nlet f users = List.map .name users\n",
        ),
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
            "f : Int -> (Int, Int)\nlet f = fun x -> (x, 0)\n",
            "f : Int -> (Int, Int)\nlet f = (_, 0)\n",
        ),
        (
            "f : List Int -> List Int\nlet f xs = List.map (fun x -> x * 2) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map (* 2) xs\n",
        ),
        (
            "f : List Bool -> List Bool\nlet f xs = List.map (fun b -> not b) xs\n",
            "f : List Bool -> List Bool\nlet f xs = List.map not xs\n",
        ),
        (
            "f : Bool -> Bool\nlet f = (not _)\n",
            "f : Bool -> Bool\nlet f = not\n",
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
        "f : Int -> Int\nlet f = fun x -> (fun x -> Int.abs x + 1) x + 1\n",
        "f : Int -> Int\nlet f = fun x -> x /* why */ + 1\n",
        "f : Int -> Int\nlet f = fun x -> 1\n",
        "f : Int -> Lazy Int\nlet f = fun x -> lazy (x + 1)\n",
        // numbered placeholders stay opt-in: reordered or repeated parameters keep named `fun`
        "f : Int -> Int -> Int\nlet f = fun a b -> b - a\n",
        "f : Int -> Int\nlet f = fun x -> x * x\n",
        "f : Int -> List Int -> Bool\nlet f = fun x xs -> x == 0 || List.contains x xs\n",
        // complex bodies keep named `fun`
        "f : Item -> Item\nlet f = fun m -> { ...m; price = m.price + 1.0 }\n",
        "f : Item -> Item\nlet f = fun m -> { ...m; price = 0.0 }\n",
        "f : Float -> Item\nlet f = fun p -> { price = p; name = \"\" }\n",
        "f : Int -> Int\nlet f = fun x -> if x > 0 then x else 0\n",
        "f : Bool -> Int\nlet f = fun b -> if b then 1 else 0\n",
        "f : Int -> Int\nlet f = fun x -> x * 2 + 1\n",
        "f : Int -> Bool -> Bool\nlet f = fun x flag -> x > 0 && flag\n",
        "f : Bool -> Int -> Bool\nlet f flag = fun x -> x > 0 && flag\n",
        "f : Bool -> Bool -> Bool\nlet f flag = fun b -> not b && flag\n",
        // hand-written numbered sections remain valid with no T097 error
        "f : Int -> Int\nlet f = (_1 * _1)\n",
        "f : Item -> Item\nlet f = ({ ..._1; price = _1.price + 1.0 })\n",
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

#[test]
fn a_private_or_local_declaration_takes_its_shorter_form() {
    let module = |body: &str| {
        format!("module App.Main exposing (main)\n\n{body}main : Unit -> Int\nlet main () = 0\n")
    };
    let fix = |body: &str| {
        let source = module(body);
        let mut sources = SourceMap::default();
        let mut project = library(&mut sources);
        project.config.thresholds = Thresholds {
            short_functions: ShortFunctions::Require,
            ..Thresholds::default()
        };
        let diagnostics = check(
            &host(&source),
            &mut sources,
            Some(&project),
            &[PathBuf::from("/p/src/App/Main.fl")],
        );
        let mut edits: Vec<_> = diagnostics
            .iter()
            .filter(|d| d.code == codes::T097)
            .flat_map(|d| d.fixes.iter().flat_map(|f| &f.edits))
            .collect();
        edits.sort_by_key(|e| e.span.start);
        let mut out = source.clone();
        for edit in edits.iter().rev() {
            out.replace_range(
                edit.span.start as usize..edit.span.end as usize,
                &edit.replacement,
            );
        }
        (source, out)
    };
    for (written, want) in [
        (
            "/// One more.\ninc : Int -> Int\nlet inc x = x + 1\n\n",
            "/// One more.\ninc : Int -> Int\nlet inc = (+ 1)\n\n",
        ),
        (
            "outer : Int -> Int\nlet outer n =\n  let twice x = x * 2\n  twice n\n\n",
            "outer : Int -> Int\nlet outer n =\n  let twice = (* 2)\n  twice n\n\n",
        ),
    ] {
        let (source, out) = fix(written);
        assert_eq!(out, module(want), "{source}");
    }
    for kept in [
        "sub : Int -> Int -> Int\nlet sub a b = b - a\n\n",
        "rec_inc : Int -> Int\nlet rec rec_inc x = if x > 9 then x else rec_inc (x + 1)\n\n",
        "typed : Int -> Int\nlet typed x : Int = x + 1\n\n",
        "pair : (Int, Int) -> Int\nlet pair (a, b) = a + b\n\n",
        "reset : Int -> Bool -> Unit\nlet reset id yes = if yes then { id = 0 }\n\n",
    ] {
        let (source, out) = fix(kept);
        assert_eq!(out, source);
    }
    // an exposed declaration keeps its parameters, also under `exposing (..)`
    for public in [
        "module App.Main exposing (inc)\n\ninc : Int -> Int\nlet inc x = x + 1\n",
        "module App.Main exposing (..)\n\ninc : Int -> Int\nlet inc x = x + 1\n",
    ] {
        let reports = {
            let mut sources = SourceMap::default();
            let mut project = library(&mut sources);
            project.config.thresholds = Thresholds {
                short_functions: ShortFunctions::Require,
                ..Thresholds::default()
            };
            check(
                &host(public),
                &mut sources,
                Some(&project),
                &[PathBuf::from("/p/src/App/Main.fl")],
            )
        };
        assert!(reports.iter().all(|d| d.code != codes::T097), "{reports:?}");
    }
}

#[test]
fn a_long_or_wide_function_keeps_its_names() {
    for kept in [
        "f : Int -> Int -> Int -> Int\nlet f = fun a b c -> c - b - a\n",
        "f : Int -> String -> Int\nlet f = fun acc s -> acc + String.length s\n",
        "f : Int -> Int\nlet f = fun x ->\n  x\n    * 2\n    - 1\n",
    ] {
        let reports = run(kept, ShortFunctions::Require);
        assert!(
            reports.iter().all(|d| d.code != codes::T097),
            "{kept}: {reports:?}"
        );
    }
}

/// Functions of this module that the forwarding cases call.
pub(super) const CALLED: &str = "import Checks\n\nrefined type Email = String where Checks.email\n\nadd : Int -> Int -> Int\nlet add a b = a + b\n\nnegate : Int -> Int\nlet negate x = 0 - x\n\nrate : Unit -> Float\nlet rate () = 0.9\n\n";

#[test]
fn a_forwarding_function_is_the_call_it_makes() {
    for (written, want) in [
        // a reference, when the head is a value
        (
            "f : List Int -> List Int\nlet f xs = List.map (fun x -> negate x) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map negate xs\n",
        ),
        (
            "f : List String -> List Int\nlet f xs = List.map (fun s -> String.length s) xs\n",
            "f : List String -> List Int\nlet f xs = List.map String.length xs\n",
        ),
        (
            "f : Int -> List Int -> List Int\nlet f = fun n xs -> List.take n xs\n",
            "f : Int -> List Int -> List Int\nlet f = List.take\n",
        ),
        (
            "f : List Int -> List (Option Int)\nlet f xs = List.map (fun x -> Some x) xs\n",
            "f : List Int -> List (Option Int)\nlet f xs = List.map Some xs\n",
        ),
        (
            "f : List Int -> List Int\nlet f xs = List.map (negate _) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map negate xs\n",
        ),
        // a partial application of this module's function, which names
        // more parameters than it is given, of values
        (
            "f : List Int -> List Int\nlet f xs = List.map (fun x -> add 1 x) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map (add 1) xs\n",
        ),
        (
            "f : List Int -> List Int\nlet f xs = List.map (add 1 _) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map (add 1) xs\n",
        ),
        // otherwise the application hole, which runs everything at the call
        (
            "f : List Int -> List Int\nlet f xs = List.map (fun x -> add (List.length xs) x) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map (add (List.length xs) _) xs\n",
        ),
        (
            "f : List Int -> List Int\nlet f xs = List.map (fun x -> add x 1) xs\n",
            "f : List Int -> List Int\nlet f xs = List.map (add _ 1) xs\n",
        ),
        (
            "f : List (List Int) -> List (List Int)\nlet f xs = List.map (fun x -> List.take 2 x) xs\n",
            "f : List (List Int) -> List (List Int)\nlet f xs = List.map (List.take 2 _) xs\n",
        ),
        // lifted to the runtime arrow the `fun` has, the call is no reference
        (
            "f : Int -> Int ->{IO} Int\nlet f = fun x -> add x\n",
            "f : Int -> Int ->{IO} Int\nlet f = add _\n",
        ),
        // a composition of an accessor and a section of a value
        (
            "f : Item -> Float\nlet f = .price >> (* 0.9)\n",
            "f : Item -> Float\nlet f = (_.price * 0.9)\n",
        ),
        (
            "f : List Item -> List Float\nlet f items = List.map ((10.0 -) << .price) items\n",
            "f : List Item -> List Float\nlet f items = List.map (10.0 - _.price) items\n",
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
fn what_would_run_at_another_time_keeps_its_form() {
    for kept in [
        // `rate ()` runs at each call in the section, once in the composition
        "f : Item -> Float\nlet f = .price >> (* rate ())\n",
        "f : String -> String\nlet f = String.trim >> String.to_lower\n",
        // dividing by ten, ten divided by, and the operator applied by name
        "f : Float -> Float\nlet f = (/ 10.0)\n",
        "f : Float -> Float\nlet f = (10.0 /)\n",
        "f : Float -> Float\nlet f = fun x -> (/) (rate ()) x\n",
        // the call is lifted to the runtime arrow its hole has
        "f : Int -> Int ->{IO} Int\nlet f = add _\n",
        // `Email.prove` is only applied: no reference, and a hole is the `fun`
        "f : String -> Option Email\nlet f = fun s -> if Email.check s then Some (Email.prove s) else None\n",
        // the parameter used inside an argument
        "f : Int -> Int\nlet f = fun x -> negate (x + 1)\n",
    ] {
        let kept = format!("{CALLED}{kept}");
        let reports = run(&kept, ShortFunctions::Require);
        assert!(
            reports.iter().all(|d| d.code != codes::T097),
            "{kept}: {reports:?}"
        );
    }
}

#[test]
fn a_fix_carries_its_rule_safety_costs_and_the_text_it_was_checked_against() {
    let body = "f : Float -> Float\nlet f = fun x -> 10.0 / x\n";
    let source = format!("{HEAD}{body}");
    let reports = run(body, ShortFunctions::Require);
    let [fix] = &reports[0].fixes[..] else {
        panic!("{reports:?}")
    };
    let rewrite = fix.rewrite.as_ref().expect("a rewrite");
    assert_eq!(rewrite.rule, "canonical.operator-section");
    assert_eq!(rewrite.safety, Safety::DesugaringEquivalent);
    assert!(fix.safe);
    assert_eq!(rewrite.before, "fun x -> 10.0 / x");
    assert_eq!(rewrite.costs[1], Cost { tokens: 4, rank: 4 });
    assert!(rewrite.costs[1] < rewrite.costs[0], "{rewrite:?}");
    assert!(fix.current(&source));
    // the same source checks to the same rewrite again
    assert_eq!(run(body, ShortFunctions::Require), reports);
    // a source changed where the edit goes no longer takes it
    assert!(!fix.current(&source.replace("10.0 / x", "10.0 / (x)")));
}

#[test]
fn neither_direction_of_a_one_operand_operator_is_rewritten_to_the_other() {
    // `(10.0 /)` and `(/) 10.0` are four tokens each: the lambda becomes the
    // section, and neither written form is turned into the other
    for kept in [
        "f : Float -> Float\nlet f = (10.0 /)\n",
        "f : Float -> Float\nlet f = (/) 10.0\n",
    ] {
        let reports = run(kept, ShortFunctions::Require);
        assert!(
            reports.iter().all(|d| d.code != codes::T097),
            "{kept}: {reports:?}"
        );
    }
}

#[test]
fn a_forwarding_rewrite_names_its_rule_and_why_it_keeps_the_function() {
    for (body, rule, safety) in [
        (
            "f : List Int -> List Int\nlet f xs = List.map (fun x -> negate x) xs\n",
            "canonical.reference",
            Safety::ProvenSafe,
        ),
        (
            "f : List Int -> List Int\nlet f xs = List.map (fun x -> add 1 x) xs\n",
            "canonical.partial-application",
            Safety::ProvenSafe,
        ),
        (
            "f : List Int -> List Int\nlet f xs = List.map (fun x -> add x 1) xs\n",
            "canonical.application-hole",
            Safety::DesugaringEquivalent,
        ),
        (
            "f : Item -> Float\nlet f = .price >> (* 0.9)\n",
            "canonical.anonymous-section",
            Safety::DesugaringEquivalent,
        ),
    ] {
        let reports = run(&format!("{CALLED}{body}"), ShortFunctions::Require);
        let [fix] = &reports[0].fixes[..] else {
            panic!("{body}: {reports:?}")
        };
        let rewrite = fix.rewrite.as_ref().expect("a rewrite");
        assert_eq!((rewrite.rule, rewrite.safety), (rule, safety), "{body}");
        assert!(fix.safe, "{body}");
    }
}
