use super::super::tests::{action, applied, main};
use crate::diagnostics::Severity;

const HEAD: &str = "module App.Main exposing (..)

inc : Int -> Int
let inc x = x + 1

sub : Int -> Int -> Int
let sub x y = x - y

run : Int -> Int
let run value =
  ";

fn rewrite(before: &str, needle: &str, title: &str, after: &str) {
    let (fixture, source) = main(&format!("{HEAD}{before}\n"));
    let at = fixture.at("App.Main", needle, 0);
    let change = action(&fixture, at, at, title).expect("pipeline rewrite");
    assert_eq!(change.kind, "refactor.rewrite");
    let fixed = applied(&source, &change);
    assert_eq!(fixed, format!("{HEAD}{after}\n"));
    let (checked, _) = main(&fixed);
    let diagnostics = &checked.ide().analysis.diagnostics;
    assert!(
        diagnostics.iter().all(|d| d.severity != Severity::Error),
        "{fixed}\n{diagnostics:?}"
    );
}

#[test]
fn round_trips_unary_and_final_curried_arguments() {
    for (call, pipe) in [
        ("inc value", "value |> inc"),
        ("sub 10 value // keep", "value |> sub 10 // keep"),
        ("inc (value + 1)", "(value + 1) |> inc"),
    ] {
        rewrite(call, call, "Convert call to pipeline", pipe);
        rewrite(pipe, "|>", "Convert pipeline to call", call);
    }
}

#[test]
fn preserves_precedence_and_consumes_only_one_stage() {
    rewrite(
        "inc value * 2",
        "inc value",
        "Convert call to pipeline",
        "(value |> inc) * 2",
    );
    rewrite(
        "value + 2 |> inc",
        "|>",
        "Convert pipeline to call",
        "inc (value + 2)",
    );
    rewrite(
        "value |> inc |> inc",
        "|> inc\n",
        "Convert pipeline to call",
        "inc (value |> inc)",
    );
    rewrite(
        "inc value |> inc",
        "inc value",
        "Convert call to pipeline",
        "value |> inc |> inc",
    );
}

#[test]
fn refuses_effects_mutable_reads_holes_and_interleaved_comments() {
    for (body, needle) in [
        ("sub (echo value) value", "sub (echo"),
        ("let mut x = value\n  inc x", "inc x\n"),
        ("sub (inc value) (inc value)", "sub (inc"),
        ("inc /* keep */ value", "inc /*"),
        ("(sub _ value) 1", "sub _"),
        ("(sub _1 value) 1", "sub _1"),
    ] {
        let (fixture, _) = main(&format!("{HEAD}{body}\n"));
        let at = fixture.at("App.Main", needle, 0);
        assert!(
            action(&fixture, at, at, "Convert call to pipeline").is_none(),
            "{body}"
        );
    }
    for body in [
        "value |> sub (echo value)",
        "let mut x = value\n  x |> inc",
        "inc value |> sub (inc value)",
        "value /* keep */ |> inc",
        "value |> sub _ 1",
        "value |> (sub _1 1)",
    ] {
        let (fixture, _) = main(&format!("{HEAD}{body}\n"));
        let at = fixture.at("App.Main", "|>", 0);
        assert!(
            action(&fixture, at, at, "Convert pipeline to call").is_none(),
            "{body}"
        );
    }
}
