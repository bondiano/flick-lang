use super::super::tests::{action, applied, main};
use crate::diagnostics::Severity;

const HEAD: &str = "module App.Main exposing (..)\n\ntype Event = A Int | B Int | C Int\n\nf : Event -> Int\nlet f event =\n  match event with\n  | ";

fn rewrite(source: &str, at: &str, title: &str, expected: &str) {
    let (fixture, text) = main(source);
    let offset = fixture.at("App.Main", at, 0);
    let change = action(&fixture, offset, offset, title).expect("arm rewrite");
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
fn same_binding_survives_merge_from_either_arm_and_split() {
    let separate = format!("{HEAD}A n -> n\n  | B n -> n\n  | C _ -> 0\n");
    let joined = format!("{HEAD}A n | B n -> n\n  | C _ -> 0\n");
    for at in ["A n", "B n"] {
        rewrite(&separate, at, "Merge match arms", &joined);
    }
    rewrite(&joined, "B n", "Split match arm", &separate);
}

#[test]
fn merge_discards_only_unused_names_and_keeps_source_order() {
    let separate = format!("{HEAD}A a -> 0\n  | C c -> 0\n  | B _ -> 0\n");
    let joined = format!("{HEAD}A _ | C _ | B _ -> 0\n");
    rewrite(&separate, "C c", "Merge match arms", &joined);
    rewrite(
        &joined,
        "C _",
        "Split match arm",
        &separate.replace("A a", "A _").replace("C c", "C _"),
    );
}

#[test]
fn refuses_guards_comments_nonadjacent_arms_and_different_bindings() {
    for (arms, at, title) in [
        (
            "A x when x > 0 -> 1\n  | B _ -> 1\n  | _ -> 0",
            "A x",
            "Merge match arms",
        ),
        (
            "A _ -> 1\n  // keep\n  | B _ -> 1\n  | C _ -> 0",
            "A _",
            "Merge match arms",
        ),
        (
            "A _ -> 1\n  | B _ -> 0\n  | C _ -> 1",
            "A _",
            "Merge match arms",
        ),
        (
            "A x | B x when x > 0 -> 1\n  | _ -> 0",
            "A x",
            "Split match arm",
        ),
        (
            "A _ | /* keep */ B _ -> 1\n  | C _ -> 0",
            "A _",
            "Split match arm",
        ),
        ("(A x | B x) -> x\n  | C _ -> 0", "A x", "Split match arm"),
    ] {
        let (f, _) = main(&format!("{HEAD}{arms}\n"));
        let cursor = f.at("App.Main", at, 0);
        assert!(action(&f, cursor, cursor, title).is_none(), "{arms}");
    }

    // One arm reads its payload, the other reads an outer binding of the same name.
    let source = format!("{HEAD}A x -> x\n  | B _ -> x\n  | C _ -> 0\n")
        .replace("f : Event", "x : Int\nlet x = 1\n\nf : Event");
    let (f, _) = main(&source);
    let at = f.at("App.Main", "A x", 0);
    assert!(action(&f, at, at, "Merge match arms").is_none());
}
