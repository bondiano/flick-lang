use super::{Lit, Pat, V, agrees, arm, c};

#[test]
fn empty_record_and_tuple_patterns_agree_with_sequential_matching() {
    let rec_val = V::Rec(vec![("a", V::Int(1))]);
    let rec_val_other = V::Rec(vec![("a", V::Int(2))]);
    let empty_rec = V::Rec(vec![]);

    // Bare empty record pattern
    agrees(
        &[arm(Pat::Record(vec![]), false)],
        &[empty_rec.clone(), rec_val.clone()],
    );

    // Guarded empty record pattern with fallback
    agrees(
        &[arm(Pat::Record(vec![]), true), arm(Pat::Wild, false)],
        &[empty_rec, rec_val.clone()],
    );

    // Empty record pattern mixed with non-empty record pattern
    agrees(
        &[
            arm(
                Pat::Record(vec![("a".into(), Pat::Lit(Lit::Int(1)))]),
                false,
            ),
            arm(Pat::Record(vec![]), false),
        ],
        &[rec_val.clone(), rec_val_other],
    );

    // Nested inside a constructor and as-pattern
    agrees(
        &[
            arm(
                c(
                    "Some",
                    vec![Pat::As(Box::new(Pat::Record(vec![])), "r".into())],
                ),
                false,
            ),
            arm(c("None", vec![]), false),
        ],
        &[V::Con("Some", vec![rec_val]), V::Con("None", vec![])],
    );

    // Empty tuple pattern
    agrees(&[arm(Pat::Tuple(vec![]), false)], &[V::Tuple(vec![])]);
}
