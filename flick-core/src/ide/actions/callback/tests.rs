use super::super::tests::{action, applied, main};
use crate::diagnostics::Severity;

const HEAD: &str = "module App.Main exposing (..)\n\nwith_value : Int -> (Int -> Int) -> Int\nlet with_value n f = f n\n\nrun : Int -> Int\nlet run n =";

fn rewrite(source: &str, needle: &str, title: &str, expected: &str) {
    let (f, text) = main(source);
    let at = f.at("App.Main", needle, 0);
    let change = action(&f, at, at, title).expect("callback refactor");
    assert_eq!(change.kind, "refactor.rewrite");
    let result = applied(&text, &change);
    assert_eq!(result, expected);
    let (checked, _) = main(&result);
    let diagnostics = &checked.ide().analysis.diagnostics;
    assert!(
        diagnostics.iter().all(|d| d.severity != Severity::Error),
        "{diagnostics:?}"
    );
}

#[test]
fn round_trip_moves_just_the_continuation_and_keeps_captures() {
    let before = format!(
        "{HEAD}\n  let input = n + 1\n  use x <- with_value input\n  let y = x + n\n  y * y\n"
    );
    let explicit = format!(
        "{HEAD}\n  let input = n + 1\n  with_value input (fun x ->\n    let y = x + n\n    y * y)\n"
    );
    rewrite(&before, "use x", "Expand use to callback", &explicit);
    rewrite(&explicit, "fun x", "Convert callback to use", &before);
}

#[test]
fn inline_let_moves_to_a_block_and_empty_use_passes_unit() {
    let head =
        "module App.Main exposing (..)\n\nrun : ((Unit -> Int) -> Int) -> Int\nlet run call =";
    let sugared = format!("{head}\n  use <- call\n  42\n");
    rewrite(
        &format!("{head} call (fun () -> 42)\n"),
        "fun ()",
        "Convert callback to use",
        &sugared,
    );
    rewrite(
        &sugared,
        "use <-",
        "Expand use to callback",
        &format!("{head}\n  call (fun () -> 42)\n"),
    );
}

#[test]
fn refusals_preserve_argument_order_and_comments() {
    for (body, needle, title) in [
        (
            " (with_value n (fun x -> x * x)) + n",
            "fun x",
            "Convert callback to use",
        ),
        (
            "\n  let apply f x = f x\n  apply (fun x -> x * x) n",
            "fun x",
            "Convert callback to use",
        ),
        (
            "\n  let visit f = f n\n  visit (fun _ -> ())\n  n",
            "fun _",
            "Convert callback to use",
        ),
        (
            " with_value n /* keep */ (fun x -> x * x)",
            "fun x",
            "Convert callback to use",
        ),
        (
            "\n  use x <- with_value n // keep\n  x * x",
            "use x",
            "Expand use to callback",
        ),
        (
            "\n  use x <- with_value _\n  x * x",
            "use x",
            "Expand use to callback",
        ),
    ] {
        let (f, _) = main(&format!("{HEAD}{body}\n"));
        let at = f.at("App.Main", needle, 0);
        assert!(action(&f, at, at, title).is_none(), "{body}");
    }
}
