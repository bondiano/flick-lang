use super::storage::{load, owned_counter, store};
use super::*;
use crate::syntax::{Storage, StorageOwner};
use flick_ir::StorageFieldMode;

/// An `Owned` record whose plain field `inner` owns a counter.
fn owned_holder() -> Term {
    konst(
        Const::Storage(Storage::Alloc(
            StorageOwner::Exclusive,
            Rc::from([
                ("n".into(), StorageFieldMode::Mutable),
                ("inner".into(), StorageFieldMode::Plain),
            ]),
        )),
        vec![record(&[("n", int(0)), ("inner", owned_counter())])],
    )
}

/// A holder lent as `o` in region `s`, and inside its callback its field
/// `inner` lent as `i` in `t`, exclusively or shared; `around` wraps the
/// field's loan in the outer callback.
fn field_loan(exclusive: bool, inner: Term, around: impl FnOnce(Term) -> Term) -> Term {
    let field = konst(
        Const::Storage(Storage::Load(
            StorageOwner::Local("s".into()),
            "inner".into(),
        )),
        vec![var("o")],
    );
    let_(
        "h",
        owned_holder(),
        konst(
            Const::Storage(Storage::Borrow("s".into(), true)),
            vec![
                var("h"),
                Term::lam(
                    "o",
                    around(konst(
                        Const::Storage(Storage::Borrow("t".into(), exclusive)),
                        vec![field, Term::lam("i", inner)],
                    )),
                ),
            ],
        ),
    )
}

#[test]
fn a_field_is_lent_in_place_and_its_view_used_again_after() {
    let writes = let_("_", store("t", "i", int(2)), load("t", "i"));
    let (t, _) = infer(&field_loan(true, writes.clone(), |call| call)).expect("a field loan");
    assert_eq!(t, ty("Int"));
    let (t, _) = infer(&field_loan(true, writes, |call| {
        let_(
            "k",
            call,
            let_("_", store("s", "o", var("k")), load("s", "o")),
        )
    }))
    .expect("the view is written once the field's loan has closed");
    assert_eq!(t, ty("Int"));
    let (t, _) = infer(&field_loan(false, load("s", "o"), |call| call))
        .expect("a shared loan of a field reads the view around it");
    assert_eq!(t, ty("Int"));
}

#[test]
fn an_exclusive_field_loan_freezes_its_view() {
    for body in [load("s", "o"), store("s", "o", int(1))] {
        let err = infer(&field_loan(true, body, |call| call))
            .expect_err("the view is frozen while its field is lent")
            .to_string();
        assert!(err.contains("frozen while a field of it is lent"), "{err}");
    }
    let err = infer(&field_loan(false, store("s", "o", int(1)), |call| call))
        .expect_err("a shared loan's callback changes nothing")
        .to_string();
    assert!(err.contains("changes nothing around it"), "{err}");
}
