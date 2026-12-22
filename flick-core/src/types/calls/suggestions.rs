use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::types::lint_tests::{HEAD, check};

fn unknown(text: &str) -> Diagnostic {
    check(text)
        .into_iter()
        .find(|d| d.code == codes::T001)
        .expect("an unknown name")
}

#[test]
fn an_imported_value_precedes_a_stub_even_for_partial_application() {
    for (signature, body, name) in [
        ("NE.NonEmpty Int -> Int", "xs = head xs", "head"),
        ("NE.NonEmpty Int -> Int", "= head", "head"),
        (
            "Int -> List Int -> NE.NonEmpty Int",
            "x = append x",
            "append",
        ),
    ] {
        let mut text =
            format!("{HEAD}import NonEmpty as NE\n\nkeep : {signature}\nlet keep {body}\n");
        let d = unknown(&text);
        let fix = &d.fixes[0];
        assert!(!fix.safe);
        let [edit] = fix.edits.as_slice() else {
            panic!("{fix:?}")
        };
        assert_eq!(edit.replacement, format!("NE.{name}"));
        assert_eq!(Some(edit.span), d.span);
        text.replace_range(
            edit.span.start as usize..edit.span.end as usize,
            &edit.replacement,
        );
        let checked = check(&text);
        assert!(
            checked.iter().all(|d| d.severity != Severity::Error),
            "{checked:?}"
        );
    }
}

#[test]
fn imported_candidates_are_deterministic_and_use_only_in_scope_qualifiers() {
    let source = format!(
        "{HEAD}import NonEmpty as Z\nimport List as A\n\nkeep : Z.NonEmpty Int -> Int\nlet keep = length\n"
    );
    let d = unknown(&source);
    let suggestions: Vec<_> = d
        .fixes
        .iter()
        .map(|f| f.edits[0].replacement.as_str())
        .collect();
    assert_eq!(suggestions, ["A.length", "Z.length"]);
    for body in [
        "keep : Int\nlet keep = head\n",
        "import List.Core as Hidden\n\nkeep : List Int -> Int\nlet keep = length\n",
    ] {
        let d = unknown(&format!("{HEAD}{body}"));
        assert!(
            d.fixes
                .iter()
                .all(|f| !f.edits[0].replacement.contains('.')),
            "{d:?}"
        );
    }
}

#[test]
fn misspellings_offer_each_nearest_local_as_a_separate_manual_fix() {
    let source = format!("{HEAD}keep : Int\nlet keep =\n  let fist = 2\n  let first = 1\n  frst\n");
    let d = unknown(&source);
    let suggestions: Vec<_> = d
        .fixes
        .iter()
        .map(|fix| {
            assert!(!fix.safe);
            assert_eq!(fix.edits.len(), 1);
            assert_eq!(Some(fix.edits[0].span), d.span);
            fix.edits[0].replacement.as_str()
        })
        .collect();
    assert_eq!(suggestions, ["first", "fist"]);
}
