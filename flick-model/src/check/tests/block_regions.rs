//! The region of a step in a block, when its handle comes from outside.

use super::storage::{block, mutable_record};
use super::*;
use crate::syntax::{Storage, StorageOwner};
use flick_ir::StorageFieldMode;

/// The step of an inner block on a handle from outside it, whose region is
/// not known yet, is on the arrow of the function that takes the handle.
#[test]
fn a_step_that_waits_for_its_region_stays_on_the_arrow() {
    let region = || Type::Var(Var::Named("s".into()));
    let handle = [region(), mutable_record("n", ty("Int"))]
        .into_iter()
        .fold(Type::con("Prelude", "Local"), Type::app);
    let state = Path::new("$storage", "State");
    let mut row = Row::none();
    row.elems.insert(state.clone(), Rc::from([region()]));
    let mut d = decls();
    let step = Path::new(T, "step");
    d.values.insert(
        step.clone(),
        Scheme {
            vars: vec![("s".into(), Kind::Region)],
            ..mono(Type::fun(
                handle,
                Stage::Runtime(row, Row::none()),
                ty("Unit"),
            ))
        },
    );
    let f = Term::lam("e", block("inner", Term::app(Term::Global(step), var("e"))));
    let (t, _) = Checker::new(&d)
        .infer_top(&f)
        .expect("the handle is the caller's");
    let Type::Captured(f, _) = t else {
        panic!("a function: {t}")
    };
    let Type::Fun(handle, Stage::Runtime(row, _), _) = &*f else {
        panic!("the step is lost: {f}")
    };
    let Type::App(owner, _) = &**handle else {
        panic!("a handle: {handle}")
    };
    let Type::App(_, region) = &**owner else {
        panic!("a region: {owner}")
    };
    assert_eq!(row.elems[&state][0], **region);
}

/// A function that reads a handle its parameter gave holds the region of the
/// handle, also when it only reads a field that nothing writes.
#[test]
fn a_function_shows_the_region_of_a_handle_from_a_parameter() {
    let region = Var::Named("s".into());
    let cell = Type::Record(Fields {
        fields: [("n".into(), ty("Int"))].into(),
        tail: None,
        excluded: BTreeSet::new(),
    });
    let handle = [Type::Var(region.clone()), cell]
        .into_iter()
        .fold(Type::con("Prelude", "Local"), Type::app);
    let read = konst(
        Const::Storage(Storage::Load(StorageOwner::Local("s".into()), "n".into())),
        vec![var("c")],
    );
    let make = Term::lam("c", Term::lam("_", read));
    let signature = |held| Scheme {
        vars: vec![("s".into(), Kind::Region)],
        ..mono(Type::fun(
            handle.clone(),
            Stage::Pure,
            Type::Captured(Rc::new(Type::fun(ty("Unit"), Stage::Pure, ty("Int"))), held),
        ))
    };
    let shown = Caps::owner().union(&Caps::atom(region));
    assert_eq!(check(&make, &signature(shown)), Ok(()));
    rejected_by(check(&make, &signature(Caps::owner())), "Cap-Storage");
}

/// A value of any type leaves the slot of a block when `^{}` bounds it there.
/// Without the bound the slot may hold what reaches the block.
#[test]
fn a_bounded_value_leaves_the_slot_that_holds_it() {
    let slot = konst(
        Const::Storage(Storage::Alloc(
            StorageOwner::Local("s".into()),
            Rc::from([("v".into(), StorageFieldMode::Mutable)]),
        )),
        vec![record(&[("v", var("x"))])],
    );
    let read = konst(
        Const::Storage(Storage::Load(StorageOwner::Local("s".into()), "v".into())),
        vec![var("c")],
    );
    let keep = Term::lam("x", block("s", let_("c", slot, read)));
    let bounded = Type::Bounded(Rc::new(a()), Caps::default());
    assert_eq!(
        check(&keep, &poly(Type::fun(bounded, Stage::Pure, a()))),
        Ok(())
    );
    rejected_by(
        check(&keep, &poly(Type::fun(a(), Stage::Pure, a()))),
        "Storage",
    );
}
