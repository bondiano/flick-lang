//! The rule families of `[lint] short-functions` (FLICK-T097), each with a
//! function fixed to its shortest form, which checks again with nothing left
//! to shorten, and one kept because its rewrite would change a binding, an
//! owner or a stage. `identity` is the Prelude's or not written at all, and
//! the fixes of other lints on the same function settle with T097's.

use super::short_functions::{fix, reports};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::fmt::canonical;
use crate::types::ShortFunctions;

const HEAD: &str = "module App.Main exposing (..)

import Int
import List
import Option
import String
import Std.Base exposing (identity)

type alias Item = { price : Float; name : String }

type error Missing = Missing String

service Store =
  load : String ->{; Missing} Int

";

/// A family, a function of it and its shortest form.
const SHORTENED: [(&str, &str, &str); 10] = [
    (
        "identity",
        "f : List Int -> List Int\nlet f xs = List.map (fun x -> x) xs\n",
        "f : List Int -> List Int\nlet f xs = List.map identity xs\n",
    ),
    (
        "identity, a local function",
        "f : Int -> Int\nlet f n =\n  let g x = x\n  g n\n",
        "f : Int -> Int\nlet f n =\n  let g = identity\n  g n\n",
    ),
    (
        "list",
        "f : Int -> List Int\nlet f = fun x -> [x, 0]\n",
        "f : Int -> List Int\nlet f = ([_, 0])\n",
    ),
    (
        "higher-order callee",
        "f : (Int -> Int) -> Int\nlet f = fun g -> g 1\n",
        "f : (Int -> Int) -> Int\nlet f = (_ 1)\n",
    ),
    (
        "range",
        "f : Int -> List Int\nlet f = fun n -> [0..n]\n",
        "f : Int -> List Int\nlet f = ([0.._])\n",
    ),
    (
        "lazy fallback",
        "f : Option Int -> Int\nlet f = fun o -> o orelse 0\n",
        "f : Option Int -> Int\nlet f = (_ orelse 0)\n",
    ),
    (
        "lazy fallback operand",
        "f : Int -> Int\nlet f = fun d -> None orelse d\n",
        "f : Int -> Int\nlet f = (None orelse _)\n",
    ),
    (
        "short-circuit",
        "f : Bool -> Bool\nlet f = fun b -> b && true\n",
        "f : Bool -> Bool\nlet f = (_ && true)\n",
    ),
    (
        "negation",
        "f : Int -> Int\nlet f = fun x -> -x\n",
        "f : Int -> Int\nlet f = (-_)\n",
    ),
    (
        "propagation",
        "f : Result Missing Int ->{; Missing} Int\nlet f = fun r -> r? + 1\n",
        "f : Result Missing Int ->{; Missing} Int\nlet f = (_? + 1)\n",
    ),
];

/// A family and a function of it whose rewrite would change what a name
/// binds, which parentheses own a hole, when something runs, or would force
/// numbered placeholders or a complex section body.
const KEPT: [(&str, &str); 25] = [
    (
        "identity, a parameter",
        "f : (Int -> Int) -> List Int -> List Int\nlet f identity xs = List.map (fun x -> x) xs\n",
    ),
    (
        "identity, a signature written apart",
        "type alias Count = Int\n\nf : Count -> Int\nlet f n = n\n",
    ),
    (
        "identity, a local signature written apart",
        "f : Int -> Int\nlet f n =\n  g : Count -> Int\n  let g x = x\n  g n\n\ntype alias Count = Int\n",
    ),
    (
        "identity, its own declaration",
        "f : Int -> Int\nlet f n =\n  let identity x = x\n  identity n\n",
    ),
    (
        "list",
        "f : Int -> List (Int, Int)\nlet f = fun x -> [(x, 0)]\n",
    ),
    (
        "tuple, repeated",
        "f : Int -> (Int, Int)\nlet f = fun x -> (x, x)\n",
    ),
    (
        "record, multi-field",
        "f : Float -> Item\nlet f = fun p -> { price = p; name = \"\" }\n",
    ),
    (
        "record, parenthesized field",
        "f : Float -> Item\nlet f = fun p -> { price = (p + 1.0); name = \"\" }\n",
    ),
    (
        "record update",
        "f : Item -> Item\nlet f = fun i -> { ...i; price = 0.0 }\n",
    ),
    (
        "record update, repeated",
        "f : Item -> Item\nlet f = fun i -> { ...i; price = i.price * 2.0 }\n",
    ),
    (
        "higher-order callee",
        "f : (Int -> Int) -> Int\nlet f = fun g -> g (g 1)\n",
    ),
    (
        "range",
        "f : Int -> List Int\nlet f = fun n -> [0..(n - 1)]\n",
    ),
    (
        "lazy fallback",
        "f : Option Int -> Int\nlet f = fun o -> (o orelse 0) + 1\n",
    ),
    (
        "short-circuit",
        "f : Bool -> Bool\nlet f = fun b -> b && (b || false)\n",
    ),
    (
        "compound boolean",
        "f : Bool -> Int -> Bool\nlet f flag = fun x -> x > 0 && flag\n",
    ),
    (
        "compound arithmetic",
        "f : Int -> Int\nlet f = fun x -> x * 2 + 1\n",
    ),
    (
        "negation",
        "f : Int -> Bool\nlet f = fun x -> not (x > 0)\n",
    ),
    (
        "conditional",
        "f : Bool -> Int\nlet f = fun b -> if b then 1 else 0\n",
    ),
    (
        "conditional, repeated",
        "f : Int -> Int\nlet f = fun x -> if x > 0 then x else 0\n",
    ),
    (
        "conditional, multi-line",
        "f : Bool -> Int\nlet f = fun b ->\n  if b then 1\n  else 0\n",
    ),
    (
        "match expression",
        "f : Option Int -> Int\nlet f = fun o -> match o with | Some n -> n | None -> 0\n",
    ),
    (
        "try expression",
        "f : Result Missing Int ->{} Int\nlet f = fun r -> try r? with | Missing _ -> 0\n",
    ),
    (
        "propagation",
        "f : Result Missing Int ->{; Missing} Int\nlet f = fun r -> Int.abs (r? + 1)\n",
    ),
    (
        "handler, catch",
        "f : Result Missing Int ->{} Int\nlet f = fun r -> r? catch | Missing _ -> 0\n",
    ),
    (
        "handler",
        "f : String ->{Store} Int\nlet f = fun k -> Store.load k catch | Missing _ -> 0\n",
    ),
];

fn errors(diagnostics: &[Diagnostic]) -> Vec<&Diagnostic> {
    diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect()
}

#[test]
fn each_family_is_fixed_to_its_shortest_form_once() {
    for (family, written, want) in SHORTENED {
        let out = fix(&format!("{HEAD}{written}"));
        assert_eq!(&out[HEAD.len()..], want, "{family}");
        // it parses and checks again, with nothing shorter left
        let again = reports(&out, ShortFunctions::Require);
        assert!(errors(&again).is_empty(), "{family}: {again:?}");
        assert_eq!(fix(&out), out, "{family}: a second pass edits");
    }
}

#[test]
fn each_family_keeps_what_a_rewrite_would_change() {
    for (family, kept) in KEPT {
        let reports = reports(&format!("{HEAD}{kept}"), ShortFunctions::Require);
        // a program that does not check would keep its form for no reason
        assert!(errors(&reports).is_empty(), "{family}: {reports:?}");
    }
}

/// `Std.Base.identity` is `let identity value = value`; the same declaration
/// of a module, which built-in modules never lint, is no `= identity`.
#[test]
fn a_module_of_its_own_identity_keeps_it() {
    let source = "module App.Main exposing (ints, main)

import List

identity : a -> a
let identity value = value

ints : List Int -> List Int
let ints xs = List.map (fun x -> x) xs

main : Unit -> List Int
let main () = ints (identity [1])
";
    let reports = reports(source, ShortFunctions::Require);
    assert!(reports.iter().all(|d| d.code != codes::T097), "{reports:?}");
}

/// `flick check --fix` and `flick fmt` on the overlaps of T097 with the
/// condition, collection and option lints.
#[test]
fn other_lints_on_the_same_function_settle_with_it() {
    let analyze = |text: &str| {
        let reports = reports(text, ShortFunctions::Require);
        let file = reports
            .iter()
            .flat_map(|d| &d.fixes)
            .find_map(|f| f.edits.first())?
            .span
            .file;
        Some((reports, file))
    };
    let at = |t: String| t[HEAD.len()..].to_owned();
    for (written, fixed, formatted) in [
        // T040 reduces `if b then true else false` to `b`, then T097 writes `identity`;
        // `flick fmt` (`canonical`) leaves the `if` untouched
        (
            "f : Bool -> Bool\nlet f = fun b -> if b then true else false\n",
            "f : Bool -> Bool\nlet f = identity\n",
            "f : Bool -> Bool\nlet f = fun b -> if b then true else false\n",
        ),
        (
            "f : List Int -> List Int\nlet f xs = xs |> List.filter (fun x -> x > 0) |> List.map (fun x -> x * 2)\n",
            "f : List Int -> List Int\nlet f xs = xs |> List.filter (> 0) |> List.map (* 2)\n",
            "f : List Int -> List Int\nlet f xs = xs |> List.filter (> 0) |> List.map (* 2)\n",
        ),
        // T051 writes the call T097 then shortens to its partial application
        (
            "f : Option Int -> Int\nlet f = fun o -> match o with\n  | Some v -> v\n  | None -> 0\n",
            "f : Option Int -> Int\nlet f = Option.with_default 0\n",
            "f : Option Int -> Int\nlet f = fun o -> match o with\n  | Some v -> v\n  | None -> 0\n",
        ),
    ] {
        let text = format!("{HEAD}{written}");
        let all = canonical::fixed(&text, analyze).expect("settles");
        assert_eq!(at(all.clone()), fixed);
        assert!(
            errors(&reports(&all, ShortFunctions::Require)).is_empty(),
            "{all}"
        );
        let short = canonical::canonical(&text, analyze).expect("settles");
        assert_eq!(at(short), formatted);
    }
    // a module's own `identity` leaves T040 on a hand-written `(if _ then true else false)`
    // with no edit, not a hole alone
    let shadowed = format!(
        "{}identity : Int -> Int\nlet identity x = x\n\nf : Bool -> Bool\nlet f = (if _ then true else false)\n",
        HEAD.replace("import Std.Base exposing (identity)\n", "")
    );
    let out = canonical::fixed(&shadowed, analyze).expect("settles");
    assert!(
        out.ends_with("let f = (if _ then true else false)\n"),
        "{out}"
    );
    let left = reports(&out, ShortFunctions::Require);
    assert!(errors(&left).is_empty(), "{left:?}");
    assert!(left.iter().any(|d| {
        d.code == codes::T040 && d.fixes.iter().all(|f| !f.safe && f.edits.is_empty())
    }));
}
