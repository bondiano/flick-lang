use super::tests::{errors, sexp};

const OPS: [&str; 13] = [
    "+", "-", "*", "/", "%", "**", "++", "==", "!=", "<", "<=", ">", ">=",
];

fn body(src: &str) -> String {
    let full = sexp(&format!("let f = {src}"));
    full.strip_prefix("(LetDecl let (VarPat f) = (Block ")
        .and_then(|s| s.strip_suffix("))"))
        .expect("one expression")
        .to_owned()
}

#[test]
fn every_operator_has_a_function_and_sections() {
    for op in OPS {
        assert_eq!(
            body(&format!("({op})")),
            format!("(OperatorSection ( {op} ))")
        );
        assert_eq!(
            body(&format!("(x {op})")),
            format!("(OperatorSection ( (NameExpr x) {op} ))")
        );
        if op != "-" {
            assert_eq!(
                body(&format!("({op} x)")),
                format!("(OperatorSection ( {op} (NameExpr x) ))")
            );
        }
    }
}

#[test]
fn a_parenthesized_minus_is_still_a_negation() {
    for src in ["(-10)", "(- 10)"] {
        assert_eq!(
            body(src),
            "(ParenExpr ( (PrefixExpr - (Literal 10)) ))",
            "{src}"
        );
    }
    for src in ["(-value)", "(- value)"] {
        assert_eq!(
            body(src),
            "(ParenExpr ( (PrefixExpr - (NameExpr value)) ))",
            "{src}"
        );
    }
    assert_eq!(body("(10 -)"), "(OperatorSection ( (Literal 10) - ))");
}

#[test]
fn the_section_operator_is_the_root_of_the_completed_expression() {
    assert_eq!(
        body("(+ 10 * 2)"),
        "(OperatorSection ( + (BinExpr (Literal 10) * (Literal 2)) ))"
    );
    assert_eq!(
        body("(10 * 2 +)"),
        "(OperatorSection ( (BinExpr (Literal 10) * (Literal 2)) + ))"
    );
    assert_eq!(
        body("(* (10 + 2))"),
        "(OperatorSection ( * (ParenExpr ( (BinExpr (Literal 10) + (Literal 2)) )) ))"
    );
    assert_eq!(
        body("((10 + 2) *)"),
        "(OperatorSection ( (ParenExpr ( (BinExpr (Literal 10) + (Literal 2)) )) * ))"
    );
    assert_eq!(
        body("(** 2 ** 3)"),
        "(OperatorSection ( ** (BinExpr (Literal 2) ** (Literal 3)) ))"
    );
    assert_eq!(
        body("(10 + 2 +)"),
        "(OperatorSection ( (BinExpr (Literal 10) + (Literal 2)) + ))"
    );
    for (src, at) in [
        ("(* 10 + 2)", "+"),
        ("(+ 10 + 2)", "+"),
        ("(10 + 2 *)", "*"),
        ("(2 ** 3 **)", "**"),
        ("(if c then a else b +)", "+"),
    ] {
        assert_eq!(
            errors(&format!("let f = {src}")),
            [format!("FLICK-S023 {at}")],
            "{src}"
        );
    }
}

#[test]
fn logical_pipe_and_composition_operators_have_no_sections() {
    for op in ["&&", "||", "orelse", "|>", "<|", ">>", "<<"] {
        for src in [format!("({op})"), format!("({op} x)"), format!("(x {op})")] {
            assert_eq!(
                errors(&format!("let f = {src}")),
                [format!("FLICK-S023 {op}")],
                "{src}"
            );
        }
    }
    // inside a section body they keep their meaning
    assert_eq!(
        body("(+ (a |> f))"),
        "(OperatorSection ( + (ParenExpr ( (BinExpr (NameExpr a) |> (NameExpr f)) )) ))"
    );
}

#[test]
fn tuples_and_nested_sections_keep_their_own_parentheses() {
    assert_eq!(errors("let f = (a, b +)"), ["FLICK-S023 +"]);
    assert_eq!(
        body("(map (+ 1) xs, (1 +))"),
        "(TupleExpr ( (AppExpr (NameExpr map) (OperatorSection ( + (Literal 1) )) (NameExpr xs)) , (OperatorSection ( (Literal 1) + )) ))"
    );
    assert_eq!(
        body("f (x +) (+ y)"),
        "(AppExpr (NameExpr f) (OperatorSection ( (NameExpr x) + )) (OperatorSection ( + (NameExpr y) )))"
    );
}
