//! A sort by `Ord Int` of a list already in that order goes from a release
//! build; every other sort stays.

use super::eval_primitives_tests::emit_js_with_reviewed_primitives;
use flick_backend_support::opt::eval::EvalConfig;

const HEAD: &str = "module App exposing (..)\n\nimport List\n\n\
helper : List Int -> List Int\nlet rec helper xs = if List.length xs > 9 then helper xs else xs\n\n\
type Down = Down Int\n\ninstance Eq Down =\n  let eq (Down a) (Down b) = a == b\n\n\
instance Ord Down =\n  let compare (Down a) (Down b) = compare b a\n\n";

/// How many sorts the function `f` of `body` runs.
fn sorts(signature: &str, body: &str) -> usize {
    let text = format!("{HEAD}f : {signature}\nlet f xs = {body}\n");
    let js = emit_js_with_reviewed_primitives(&text, &EvalConfig::default()).0;
    let start = js.find("export const f =").expect("the function");
    let rest = &js[start..];
    let end = rest.find("\n};").or_else(|| rest.find(";\n"));
    let body = &rest[..end.unwrap_or(rest.len())];
    body.to_lowercase().matches("sort").count()
}

#[test]
fn a_sort_of_a_sorted_list_goes() {
    for body in [
        "xs |> List.sort |> List.sort",
        "xs |> List.sort |> List.filter (_ > 0) |> List.take 10 |> List.sort",
        "xs |> List.sort |> List.take 10 |> List.sort |> List.filter (_ > 0) |> List.sort",
    ] {
        assert_eq!(sorts("List Int -> List Int", body), 1, "{body}");
    }
    // each branch sorts once, and nothing sorts after them
    let joined =
        "List.sort (if List.length xs > 3 then List.sort xs else List.take 1 (List.sort xs))";
    assert_eq!(sorts("List Int -> List Int", joined), 2);
}

#[test]
fn a_sort_that_may_change_the_list_stays() {
    for body in [
        // another direction, a changed element, an unknown function
        "xs |> List.sort_by (fun a b -> compare b a) |> List.sort",
        "xs |> List.sort |> List.reverse |> List.sort",
        "xs |> List.sort |> List.map (_ + 1) |> List.sort",
        "xs |> List.sort |> helper |> List.sort",
        "List.sort (if List.length xs > 3 then List.sort xs else xs) |> List.take 2",
    ] {
        let sorted = sorts("List Int -> List Int", body);
        assert_eq!(sorted, 2, "{body}");
    }
    // the order of another type, a dictionary the caller gives
    assert_eq!(
        sorts("List Down -> List Down", "List.sort (List.sort xs)"),
        2
    );
    assert_eq!(
        sorts("Ord a => List a -> List a", "List.sort (List.sort xs)"),
        2
    );
    assert_eq!(
        sorts("List Float -> List Float", "List.sort (List.sort xs)"),
        2
    );
}
