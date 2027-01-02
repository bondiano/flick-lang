//! The backslash spelling of value and type lambdas.

use super::tests::{errors, parse_str, sexp, sexp_of};

#[test]
fn backslash_lambdas_bind_parameters_and_keep_their_spelling() {
    let src = r"let emails users = List.map (\user -> user.email) users";
    let tree = sexp(src);
    assert!(
        tree.contains(r"(FunExpr \ (VarPat user) -> (Block (FieldExpr (NameExpr user) . email)))"),
        "{tree}"
    );
    assert_eq!(parse_str(src).tree.text(src), src);
    assert!(
        sexp(r"let f = \(x, y) z -> fun w -> x + y + z + w")
            .contains(r"(VarPat z) -> (Block (FunExpr fun (VarPat w) ->")
    );
    assert!(sexp(r"let f = \ | Some x -> x | None -> 0").contains(r"(ClauseFunExpr \ (MatchArm"));
    assert!(sexp(r"f : Map (\x -> List x) [Int, String] -> Int").contains(r"(FunType \ "));
}

#[test]
fn a_backslash_is_not_a_keyword_name() {
    assert!(!errors(r"module M exposing (\)").is_empty());
    assert!(!errors("@\\\nlet x = 1").is_empty());
}

#[test]
fn missing_backslash_lambda_parameter_recovers_at_the_next_declaration() {
    let src = "let f = \\ -> 0\nlet g = 1\n";
    assert_eq!(errors(src), ["FLICK-S007 ->"]);
    assert!(
        sexp_of(&parse_str(src).tree, src)
            .contains("(LetDecl let (VarPat g) = (Block (Literal 1)))")
    );
}
