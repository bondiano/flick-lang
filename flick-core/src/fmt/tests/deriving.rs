use super::fmt;

#[test]
fn formats_multiple_deriving_clauses_and_via_strategies_idempotently() {
    let src = "\
unboxed type RequestCount = RequestCount Int deriving Eq,Show deriving Semigroup,Monoid via CountSum
unboxed type LatestStatus = LatestStatus (Option String)
  deriving   Eq, Show
  deriving   Semigroup, Monoid   via   (Last   String)
";
    let expected = "\
unboxed type RequestCount = RequestCount Int
  deriving Eq, Show
  deriving Semigroup, Monoid via CountSum
unboxed type LatestStatus = LatestStatus (Option String)
  deriving Eq, Show
  deriving Semigroup, Monoid via (Last String)
";
    let out = fmt(src);
    assert_eq!(out, expected);
    assert_eq!(
        fmt(&out),
        expected,
        "deriving via formatting must be idempotent"
    );
}
