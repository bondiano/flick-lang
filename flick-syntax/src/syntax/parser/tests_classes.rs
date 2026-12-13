use super::tests::{errors, parse_str, sexp, sexp_of};

#[test]
fn parses_quantified_superclass_context_on_one_or_multiple_lines() {
    let single = "class (forall m. Monad m => Monad (t m)) => MonadTrans (t : (Type -> Type) -> Type -> Type) =\n  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c\n";
    assert!(errors(single).is_empty(), "{:?}", errors(single));
    let tree = sexp(single);
    assert!(tree.contains("(ClassDecl class (Context"), "{tree}");
    assert!(
        tree.contains("(ForallType forall m . (ConstrainedType"),
        "{tree}"
    );

    let wrapped = "class (forall m.\n  Monad m => Monad (t m)) =>\n  MonadTrans (t : (Type -> Type) -> Type -> Type) =\n  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c\n";
    assert!(errors(wrapped).is_empty(), "{:?}", errors(wrapped));

    let without_outer_arrow = "class (forall m. Monad m => Monad (t m))\n";
    let parsed = parse_str(without_outer_arrow);
    assert!(!parsed.diagnostics.is_empty());
    assert!(
        !sexp_of(&parsed.tree, without_outer_arrow).contains("(Context "),
        "{}",
        sexp_of(&parsed.tree, without_outer_arrow)
    );
}
