//! Code in an `Owned` record: it may capture storage of its maker, unless
//! its qualifier is `^{}`.

use super::storage::{alloc, mutable_record};
use super::*;
use crate::syntax::{Storage, StorageOwner};
use crate::types::Caps;

fn thunk() -> Type {
    Type::fun(ty("Unit"), Stage::Pure, ty("Int"))
}

/// The scheme of a function over an `Owned` record that holds a `field`.
fn takes_owner_of(field: Type) -> Scheme {
    let payload = mutable_record("f", field);
    let owner = Type::app(Type::con("Prelude", "Owned"), payload);
    mono(Type::fun(owner, Stage::Pure, ty("Int")))
}

#[test]
fn an_owner_refuses_a_closure_over_a_cell() {
    let reads = Term::lam("_", let_("_", var("cell"), int(0)));
    let cell = konst(Const::RefMake, vec![int(1)]);
    let direct = alloc(StorageOwner::Exclusive, "f", reads.clone());
    rejected_by(infer(&let_("cell", cell.clone(), direct)), "Owned");

    // through a generic owner
    let wrap = Term::lam("x", alloc(StorageOwner::Exclusive, "f", var("x")));
    let generic = let_("wrap", wrap, Term::app(var("wrap"), reads));
    rejected_by(infer(&let_("cell", cell, generic)), "Owned");
}

#[test]
fn an_owner_holds_a_closure_that_captures_nothing() {
    let e = alloc(StorageOwner::Exclusive, "f", Term::lam("_", int(0)));
    infer(&e).expect("a closed closure is moved in");
}

#[test]
fn a_written_owner_needs_the_empty_qualifier_on_code() {
    let ignore = Term::lam("_", int(0));
    rejected_by(check(&ignore, &takes_owner_of(thunk())), "Owned");
    let task = Type::Eff(Row::none(), Row::none(), Rc::new(ty("Int")));
    rejected_by(check(&ignore, &takes_owner_of(task)), "Owned");
    // `^c` without `Send c` admits the owner element, as any qualifier written
    let rigid = Caps {
        owner: true,
        ..Caps::var(Var::Named("c".into()))
    };
    for admits in [Caps::owner(), rigid] {
        let code = Type::Captured(Rc::new(thunk()), admits);
        rejected_by(check(&ignore, &takes_owner_of(code)), "Owned");
    }
    let polymorphic = Type::Forall(Rc::new(poly(Type::fun(a(), Stage::Pure, a()))));
    rejected_by(check(&ignore, &takes_owner_of(polymorphic)), "Owned");

    let closed = Type::Captured(Rc::new(thunk()), Caps::default());
    check(&ignore, &takes_owner_of(closed)).expect("closed code is moved in");
}

#[test]
fn code_read_from_an_owner_is_called() {
    let owner = alloc(StorageOwner::Exclusive, "f", Term::lam("_", int(0)));
    let load = Const::Storage(Storage::Load(StorageOwner::Exclusive, "f".into()));
    let read = Term::app(konst(load, vec![]), var("owner"));
    let e = let_("owner", owner, Term::app(read, int(1)));
    assert_eq!(infer(&e).expect("the code is called").0, ty("Int"));
}
