//! Layout of quantified superclass and class declarations.

use super::fmt;
use crate::diagnostics::Severity;
use crate::source::SourceMap;

#[test]
fn formats_quantified_superclass_constraints_single_and_multiline() {
    let short = "class (forall m. Monad m => Monad (t m)) => MonadTrans t =\n  lift : forall m a. Monad m => m a -> t m a\n";
    let short_out = fmt(short);
    assert_eq!(
        short_out, short,
        "short quantified superclass stays on one line"
    );
    assert_eq!(
        fmt(&short_out),
        short_out,
        "short formatting must be idempotent"
    );

    let fits = "class (forall m. Monad m => Monad (t m)) => MonadTrans (t : (Type -> Type) -> Type -> Type) =\n  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c\n";
    let fits_out = fmt(fits);
    assert_eq!(
        fits_out, fits,
        "93-column quantified superclass stays on one line"
    );
    assert_eq!(
        fmt(&fits_out),
        fits_out,
        "fits formatting must be idempotent"
    );

    let long = "class (forall m. Monad m => Monad (t m), forall m. Functor m => Functor (t m)) => TransformerStack (t : (Type -> Type) -> Type -> Type) =\n  lift_stack : forall c m a. Monad m => (m a)^c -> (t m a)^c\n";
    let long_out = fmt(long);
    assert_eq!(
        long_out,
        "class (forall m. Monad m => Monad (t m), forall m. Functor m => Functor (t m)) =>\n  TransformerStack (t : (Type -> Type) -> Type -> Type) =\n  lift_stack : forall c m a. Monad m => (m a)^c -> (t m a)^c\n"
    );
    assert_eq!(
        fmt(&long_out),
        long_out,
        "long formatting must be idempotent"
    );

    let multi = "class (Eq a, forall m. Monad m => Monad (t m)) => TaggedTrans t a =\n  tag : a -> String\n";
    let multi_out = fmt(multi);
    assert_eq!(multi_out, multi);
    assert_eq!(
        fmt(&multi_out),
        multi_out,
        "multi formatting must be idempotent"
    );

    for text in [
        short_out.as_str(),
        fits_out.as_str(),
        long_out.as_str(),
        multi_out.as_str(),
    ] {
        let mut sources = SourceMap::default();
        let file = sources.add("App/Trans.fl", text);
        let errors: Vec<_> = crate::check(&sources, file)
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        assert!(
            errors.is_empty(),
            "formatted output must check cleanly:\n{text}\n{errors:?}"
        );
    }
}
