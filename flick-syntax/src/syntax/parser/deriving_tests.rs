use super::tests::{errors, sexp};

#[test]
fn deriving_via_parses_multiple_clauses_and_keeps_via_contextual() {
    let src = "\
unboxed type RequestCount = RequestCount Int
  deriving Eq, Show
  deriving Semigroup, Monoid via CountSum

unboxed type LatestStatus = LatestStatus (Option String)
  deriving Semigroup, Monoid via (Last String)

via : Int
let via = 1
";
    assert!(errors(src).is_empty(), "{:?}", errors(src));
    let tree = sexp(src);
    assert_eq!(tree.matches("DerivingClause").count(), 3, "{tree}");
    assert!(
        tree.contains("(DerivingClause deriving Semigroup , Monoid via (NameType CountSum))"),
        "{tree}"
    );
    assert!(
        tree.contains(
            "(DerivingClause deriving Semigroup , Monoid via (ParenType ( (AppType (NameType Last) (NameType String)) )))"
        ),
        "{tree}"
    );
    assert!(tree.contains("(Signature via : (NameType Int))"), "{tree}");
    assert!(
        tree.contains("(LetDecl let (VarPat via) = (Block (Literal 1)))"),
        "{tree}"
    );
}
