//! Which parentheses own `_` and the numbered placeholders (#1385, #1386).

use super::tests::{errors, sexp};

fn body(src: &str) -> String {
    let full = sexp(&format!("let f = {src}"));
    full.strip_prefix("(LetDecl let (VarPat f) = (Block ")
        .and_then(|s| s.strip_suffix("))"))
        .expect("one expression")
        .to_owned()
}

fn ok(src: &str) {
    assert!(
        errors(&format!("let f = {src}")).is_empty(),
        "{src}: {:?}",
        errors(&format!("let f = {src}"))
    );
}

#[test]
fn parentheses_and_tuples_own_their_holes() {
    assert_eq!(
        body("(_, 0)"),
        "(SectionExpr ( (HoleExpr _) , (Literal 0) ))"
    );
    assert_eq!(
        body("(_2, _1)"),
        "(SectionExpr ( (PlaceholderExpr _2) , (PlaceholderExpr _1) ))"
    );
    assert_eq!(
        body("([_1, _1])"),
        "(SectionExpr ( (ListExpr [ (PlaceholderExpr _1) , (PlaceholderExpr _1) ]) ))"
    );
    assert_eq!(
        body("(_2 _1)"),
        "(SectionExpr ( (AppExpr (PlaceholderExpr _2) (PlaceholderExpr _1)) ))"
    );
    assert_eq!(
        body("(_.price * 0.9)"),
        "(SectionExpr ( (BinExpr (FieldExpr (HoleExpr _) . price) * (Literal 0.9)) ))"
    );
    for src in [
        "({ ..._1; n = _1.n + 1 })",
        "(_1.price)",
        "(_.?address.city)",
        "(Some _1)",
        "(f _1 x)",
        "(if _1 then _2 else 0)",
        "(match _ with\n  | Some y -> y\n  | _ -> 0)",
        "(_ orelse 0)",
        "(_1 && _2 || _3)",
        "(_1 .. _2)",
        "(_1? + 1)",
        "(_ catch\n  | E -> 0)",
    ] {
        ok(src);
        assert!(
            body(src).starts_with("(SectionExpr"),
            "{src}: {}",
            body(src)
        );
    }
}

#[test]
fn an_application_keeps_its_direct_argument_hole() {
    assert_eq!(
        body("(f _)"),
        "(ParenExpr ( (AppExpr (NameExpr f) (HoleExpr _)) ))"
    );
    assert_eq!(
        body("f (_1 + _1) _"),
        "(AppExpr (NameExpr f) (SectionExpr ( (BinExpr (PlaceholderExpr _1) + (PlaceholderExpr _1)) )) (HoleExpr _))"
    );
    assert_eq!(
        body("(f (g _1) _1)"),
        "(SectionExpr ( (AppExpr (NameExpr f) (SectionExpr ( (AppExpr (NameExpr g) (PlaceholderExpr _1)) )) (PlaceholderExpr _1)) ))"
    );
    // adjacent `_.price` is a hole with a field; `f _ .price` gives an accessor
    assert_eq!(
        body("(f _.price)"),
        "(SectionExpr ( (AppExpr (NameExpr f) (FieldExpr (HoleExpr _) . price)) ))"
    );
    assert_eq!(
        body("f _ .price"),
        "(AppExpr (NameExpr f) (HoleExpr _) (AccessorExpr (AccessorStep . price)))"
    );
}

#[test]
fn owners_reject_holes_that_name_no_function() {
    for (src, at) in [
        ("(_)", "(_)"),
        ("((_))", "(_)"),
        ("(_1)", "(_1)"),
        ("(_ + _)", "_"),
        ("(_ + _1)", "_1"),
        ("(_2 + 1)", "(_2 + 1)"),
        ("(_1 + _3)", "(_1 + _3)"),
        ("(_1 + (_2 * 2))", "(_2 * 2)"),
        ("(_ : Int)", "(_ : Int)"),
        ("(+ _)", "_"),
    ] {
        let got = errors(&format!("let f = {src}"));
        let code = if src == "(+ _)" { "S018" } else { "S024" };
        assert_eq!(got, [format!("FLICK-{code} {at}")], "{src}");
    }
    assert_eq!(errors("let f = (f _ _1)"), ["FLICK-S024 _1"]);
}

#[test]
fn barriers_keep_holes_out_of_enclosing_sections() {
    for src in [
        "(fun x -> x + _)",
        "(task { _ })",
        "(lazy _)",
        "(scope { _1 })",
    ] {
        let got = errors(&format!("let f = {src}"));
        assert_eq!(got.len(), 1, "{src}: {got:?}");
        assert!(
            got[0].starts_with("FLICK-S018") || got[0].starts_with("FLICK-S022"),
            "{src}: {got:?}"
        );
    }
    // a new section inside each scope is legal
    for src in [
        "(fun x -> (x + _))",
        "task { (_ + 1) }",
        "lazy { (_1 * _2) }",
    ] {
        ok(src);
    }
}

#[test]
fn incomplete_sections_recover_at_the_next_declaration() {
    for src in ["(_1 +", "(_.price *", "(_2.", "({ ..._1;"] {
        let text = format!("let f = {src}\nlet g = (_ + 1)\n");
        let got = errors(&text);
        assert_eq!(got.len(), 1, "{src}: {got:?}");
    }
}

/// The repairs of a section whose holes name no function: each a fix a user
/// chooses, never one `flick check --fix` makes, as each changes what the
/// section means.
#[test]
fn a_section_that_names_no_function_offers_its_repairs() {
    use crate::source::FileId;
    use crate::syntax::parse;
    use std::cmp::Reverse;
    let repaired = |src: &str| -> Vec<(String, String)> {
        let text = format!("let f = {src}");
        let parsed = parse(&text, FileId::default());
        let fixes = parsed.diagnostics.iter().flat_map(|d| &d.fixes);
        fixes
            .inspect(|fix| assert!(!fix.safe, "{}", fix.message))
            .map(|fix| {
                let mut out = text.clone();
                let mut edits = fix.edits.clone();
                edits.sort_by_key(|e| Reverse(e.span.start));
                for e in edits {
                    out.replace_range(e.span.start as usize..e.span.end as usize, &e.replacement);
                }
                (fix.message.clone(), out["let f = ".len()..].to_owned())
            })
            .collect()
    };
    let pairs = |v: &[(&str, &str)]| -> Vec<(String, String)> {
        v.iter()
            .map(|&(a, b)| (a.to_owned(), b.to_owned()))
            .collect()
    };
    assert_eq!(
        repaired("(_ + _)"),
        pairs(&[
            (
                "number them as parameters of their own, `_1`, `_2`, …",
                "(_1 + _2)"
            ),
            ("make them one parameter, `_1`", "(_1 + _1)"),
        ])
    );
    assert_eq!(
        repaired("(_ - _1)"),
        pairs(&[
            ("make `_` a parameter of its own, `_2`", "(_2 - _1)"),
            ("make `_` the same parameter as `_1`", "(_1 - _1)"),
        ])
    );
    assert_eq!(
        repaired("(_)"),
        pairs(&[("write `fun x -> x`", "fun x -> x")])
    );
    assert_eq!(
        repaired("(_4 - _2 * _4)"),
        pairs(&[("number them from `_1` without gaps", "(_2 - _1 * _2)")])
    );
}
