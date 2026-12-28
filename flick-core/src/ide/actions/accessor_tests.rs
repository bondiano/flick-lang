//! `fun x -> x.a.b` and `.a.b` rewritten into each other: offered only
//! where the meaning stays, and the result checks clean.

use super::tests::{action, applied, main};
use crate::diagnostics::{Severity, codes};

const PROGRAM: &str = "module App.Main exposing (..)

import List

type alias Address = { city : String }

type alias User = { name : String; address : Address }

cities : List User -> List String
let cities users = List.map (fun u -> u.address.city) users

get_city : User -> String
let get_city = .address.city

named : List User -> List String
let named users =
  let x = 1
  users |> List.map .name |> List.map (fun s -> s ++ show x)
";

/// The program after the action titled `title` at `needle` plus `shift`,
/// checked to have no errors.
fn rewritten(text: &str, needle: &str, shift: u32, title: &str) -> String {
    let (f, text) = main(text);
    let at = f.at("App.Main", needle, 0) + shift;
    let a = action(&f, at, at, title)
        .unwrap_or_else(|| panic!("{title} at {needle}: {:?}", f.ide().analysis.diagnostics));
    assert_eq!(a.kind, "refactor.rewrite");
    let fixed = applied(&text, &a);
    let checked = main(&fixed).0;
    // the `fun` these actions write is the subject: T097 would shorten it
    let errors: Vec<_> = (checked.ide().analysis.diagnostics.iter())
        .filter(|d| d.severity == Severity::Error && d.code != codes::T097)
        .collect();
    assert!(errors.is_empty(), "{fixed}\n{errors:?}");
    fixed
}

fn offered(text: &str, needle: &str, shift: u32, title: &str) -> bool {
    let (f, _) = main(text);
    let at = f.at("App.Main", needle, 0) + shift;
    action(&f, at, at, title).is_some()
}

#[test]
fn a_function_reading_a_path_of_its_parameter_becomes_an_accessor() {
    let fixed = rewritten(PROGRAM, "fun u", 1, "use the accessor `.address.city`");
    assert!(
        fixed.contains("let cities users = List.map (.address.city) users\n"),
        "{fixed}"
    );
}

#[test]
fn an_accessor_becomes_a_function_with_a_fresh_parameter() {
    let fixed = rewritten(
        PROGRAM,
        ".address.city\n",
        1,
        "write `.address.city` as a function",
    );
    assert!(
        fixed.contains("let get_city = fun x -> x.address.city\n"),
        "{fixed}"
    );
    // `x` is a local there: the parameter takes another name, and the
    // function is parenthesized before what follows it
    let fixed = rewritten(PROGRAM, ".name |>", 1, "write `.name` as a function");
    assert!(
        fixed.contains("users |> List.map (fun x1 -> x1.name) |> List.map"),
        "{fixed}"
    );
}

#[test]
fn the_rewrites_undo_each_other() {
    let function = rewritten(PROGRAM, ".address.city\n", 1, "write");
    let back = rewritten(&function, "fun x", 1, "use the accessor");
    assert_eq!(back, PROGRAM);
}

/// A function that does more than read a path of its one parameter, or
/// whose rewrite would lose an annotation or a comment, is left.
#[test]
fn other_functions_are_left() {
    for (from, to) in [
        (
            "fun u -> u.address.city",
            "fun (u : User) -> u.address.city",
        ),
        ("fun u -> u.address.city", "fun u -> (u.address).city"),
        (
            "fun u -> u.address.city",
            "fun u -> /* where */ u.address.city",
        ),
        (
            "fun u -> u.address.city",
            "fun u -> u.address.city ++ u.name",
        ),
        (
            "(fun u -> u.address.city) users",
            "(fun u v -> u.address.city) users users",
        ),
        ("fun u -> u.address.city", "fun u -> u.name ++ \"\""),
    ] {
        let text = PROGRAM.replace(from, to);
        assert!(!offered(&text, "fun ", 1, "use the accessor"), "{to}");
    }
}

#[test]
fn an_unfinished_accessor_is_left() {
    let text = PROGRAM.replace("let get_city = .address.city", "let get_city = .address.");
    assert!(!offered(&text, ".address.", 1, "write"));
}

const PROJECTIONS: &str = r"module App.Main exposing (..)

import List

type alias User = { id : Int; email : String; admin : Bool }

contacts : List User -> List { id : Int; email : String }
let contacts users = List.map (\u -> { id = u.id; email = u.email }) users

address : User -> { email : String }
let address = fun u -> { email = u.email }
";

#[test]
fn projection_keeps_field_order_and_the_record_around_a_single_field() {
    let fixed = rewritten(
        PROJECTIONS,
        "u.email",
        2,
        "use the projection `.{ id; email }`",
    );
    assert!(fixed.contains("List.map .{ id; email } users"), "{fixed}");
    let expanded = rewritten(&fixed, ".{ id", 3, "write `.{ id; email }` as a function");
    assert!(
        expanded.contains("List.map (fun x -> { id = x.id; email = x.email }) users"),
        "{expanded}"
    );
    let fixed = rewritten(PROJECTIONS, "fun u", 1, "use the projection");
    assert!(fixed.contains("let address = .{ email }\n"), "{fixed}");
}

#[test]
fn projection_keeps_parentheses_when_the_dot_would_attach_to_the_callee() {
    let text = PROJECTIONS.replace("List.map (", "List.map(");
    let fixed = rewritten(&text, r"\u", 0, "use the projection");
    assert!(fixed.contains("List.map(.{ id; email }) users"), "{fixed}");
}

#[test]
fn a_missing_signature_does_not_hide_the_projection() {
    let text = "module App.Main exposing (..)\nlet select = fun u -> { id = u.id }\n";
    assert!(offered(text, "fun u", 1, "use the projection `.{ id }`"));
}

#[test]
fn a_projection_only_replaces_same_name_reads_of_the_single_parameter() {
    let text = r"module App.Main exposing (main)

type alias User = { id : Int; email : String }

main : Int
let main = 1

let renamed = \u -> { address = u.email }
let nested = \u -> { email = u.contact.email }
let optional = \u -> { email = u.?email }
let unrelated other = \u -> { id = u.id; email = other.email }
let changed = \u -> { id = u.id + 1 }
let spread = \u -> { ...u; id = u.id }
let duplicate = \u -> { id = u.id; id = u.id }
let comment = \u -> { id = /* keep */ u.id }
let commented_projection = .{ id; /* keep */ email }
let typed = \(u : User) -> { id = u.id }
let multiple = \u v -> { id = u.id }
let shadowed other = \u -> { id =
  let u = other
  u.id
}
let incomplete = \u -> { id = u.id; email = u. }
";
    let (f, _) = main(text);
    let at = f.at("App.Main", ".{ id", 0);
    assert!(action(&f, at, at, "write `.{").is_none());
    for (offset, _) in text.match_indices('\\') {
        let at = super::to_u32(offset);
        assert!(
            action(&f, at, at, "use the projection").is_none(),
            "{offset}"
        );
    }
}
