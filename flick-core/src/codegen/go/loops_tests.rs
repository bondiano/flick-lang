//! Mutual tail-call loops in Go codegen.

use super::specialize_tests::{build_go_program, find_go_file};
use super::tests::app;

#[test]
fn mutually_recursive_functions_of_different_arities_compile() {
    let go = app(
        "module App exposing (main)\n\nimport Host\nimport Platform\n\n\
         f : Int -> Int\n\
         let f x = g x 0\n\n\
         g : Int -> Int -> Int\n\
         let g x y = if y == 0 then f x else y\n\n\
         main : Unit ->{Host.Console} Unit\n\
         let main () = Platform.stdout_line (show (f 3))\n",
    );
    assert!(
        go.contains(
            "func G_App__f(fb *flickrt.Fiber, state int, v0, v1 flickrt.Value) flickrt.Value"
        ),
        "{go}"
    );
    assert!(go.contains("G_App__f(fb, 0, l_x, nil)"), "{go}");
    assert!(go.contains("G_App__f(fb, 1, l_x, l_y)"), "{go}");
    assert!(go.contains("v1 = int32(0)"), "{go}");
    assert!(go.contains("state = 1"), "{go}");
    assert!(go.contains("state = 0"), "{go}");
    assert!(!go.contains("flickrt.Check(fb)"), "{go}");
}

#[test]
fn a_grouped_function_with_a_unit_or_wildcard_parameter_passes_nil_to_its_group() {
    let go = app(
        "module App exposing (main)\n\nimport Host\nimport Platform\n\n\
         start : Unit -> Int\n\
         let start () = step 0 1\n\n\
         step : Int -> Int -> Int\n\
         let step _ acc = if acc == 0 then start () else acc\n\n\
         main : Unit ->{Host.Console} Unit\n\
         let main () = Platform.stdout_line (show (start ()))\n",
    );
    assert!(!go.contains("G_App__start(fb, 0, _"), "{go}");
    assert!(!go.contains("G_App__start(fb, 1, _"), "{go}");
    assert!(go.contains("G_App__start(fb, 0, nil, nil)"), "{go}");
    assert!(go.contains("G_App__start(fb, 1, nil, l_acc)"), "{go}");
}

#[test]
fn an_effectful_mutual_group_checkpoints_each_iteration() {
    let go = app(
        "module App exposing (main)\n\nimport Host\nimport Platform\n\n\
         log_one : Int ->{Host.Console} Int\n\
         let log_one n =\n\
         \x20 if n <= 0 then 0\n\
         \x20 else\n\
         \x20   Platform.stdout_line (show n)\n\
         \x20   log_two (n - 1) n\n\n\
         log_two : Int -> Int ->{Host.Console} Int\n\
         let log_two n acc = if n <= 0 then acc else log_one (n - 1)\n\n\
         main : Unit ->{Host.Console} Unit\n\
         let main () = Platform.stdout_line (show (log_one 2))\n",
    );
    let group = go
        .split("func G_App__log_one(")
        .nth(1)
        .and_then(|rest| rest.split("\nfunc ").next())
        .expect("effectful group function");
    assert!(group.contains("flickrt.Check(fb)"), "{group}");
}

#[test]
fn locals_of_one_grouped_member_do_not_leak_into_another() {
    let go = app(
        "module App exposing (main)\n\nimport Host\nimport Platform\n\n\
         type Box = Box { a : Int; b : Int }\n\n\
         first : Box -> Int -> Int\n\
         let first box n =\n\
         \x20 let x = n + 1\n\
         \x20 match box with\n\
         \x20 | Box r -> second (x, r.a) { z = 9; a = r.b } (n - 1)\n\n\
         second : (Int, Int) -> { z : Int; a : Int } -> Int -> Int\n\
         let second pair r n =\n\
         \x20 match pair with\n\
         \x20 | (x, y) -> if n <= 0 then x + y + r.a else first (Box { a = x; b = r.a }) n\n\n\
         main : Unit ->{Host.Console} Unit\n\
         let main () = Platform.stdout_line (show (first (Box { a = 1; b = 2 }) 1))\n",
    );
    let second_case = go.split("case 1:").nth(1).expect("second member case");
    // `x` in `second` is a `flickrt.Value` bound by a tuple pattern, not `first`'s `int32`
    assert!(second_case.contains("flickrt.AsInt(l_x)"), "{second_case}");
    // `r` in `second` is a plain record, not `first`'s constructor-held record `Box`
    assert!(
        second_case.contains("flickrt.Field(l_r, \"a\")"),
        "{second_case}"
    );
    assert!(
        !second_case.contains("flickrt.FieldAt(l_r,"),
        "{second_case}"
    );
}

/// A group has the instance of a library function that compares two `Option`s,
/// whose lines are those of another file.
#[test]
fn each_member_of_a_group_names_the_lines_of_its_own_module() {
    let src = "module App.Main exposing (main)

import Host
import List
import Platform

type Tree (f : Type -> Type) a = Node a (f (Tree f a))

instance (Eq a, forall b. Eq b => Eq (f b)) => Eq (Tree f a) =
  let eq (Node x xs) (Node y ys) = eq x y && eq xs ys

main : Unit ->{Host.Arguments, Host.Console; AppError} Unit
let main () =
  let value = List.length (Platform.args ())
  let leaf : Tree Option Int = Node value None
  Platform.stdout_line (show (Node value (Some leaf) == leaf))
";
    let (artifacts, diagnostics) = build_go_program(src, true);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let go = find_go_file(&artifacts, "m_App_Main.go");
    assert!(go.contains("switch state {"), "{go}");
    let marks: Vec<_> = (go.lines())
        .filter_map(|mark| mark.split_once("/App/Main.fl:"))
        .collect();
    assert!(!marks.is_empty(), "{go}");
    for (path, line) in marks {
        let line: usize = line.parse().expect("a number");
        assert!(line <= src.lines().count(), "{path} {line}\n{go}");
    }
}

#[test]
fn a_line_is_named_once_for_what_begins_on_it() {
    let src = "module App.Main exposing (main)

import Host
import Platform

count : Int ->{Host.Console; AppError} Int
let count n =
  Platform.stdout_line (show n)
  n + 1

main : Unit ->{Host.Console; AppError} Unit
let main () =
  ignore (count 1)
  ignore (count 2)
";
    let (artifacts, diagnostics) = build_go_program(src, true);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let go = find_go_file(&artifacts, "m_App_Main.go");
    let lines: Vec<&str> = go.lines().collect();
    assert!(go.contains("/App/Main.fl:14\n"), "{go}");
    let twice = |pair: &[&str]| pair[0].starts_with("//line ") && pair[0] == pair[1];
    assert!(!lines.windows(2).any(twice), "{go}");
}
