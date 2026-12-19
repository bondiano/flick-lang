use super::*;
use crate::syntax::{Storage, StorageOwner};
use flick_ir::StorageFieldMode;

fn block(region: &str, body: Term) -> Term {
    konst(
        Const::Storage(Storage::Block(region.into())),
        vec![Term::lam("_", body)],
    )
}

fn allocate(region: &str) -> Term {
    konst(
        Const::Storage(Storage::Alloc(
            StorageOwner::Local(region.into()),
            Rc::from([("n".into(), StorageFieldMode::Mutable)]),
        )),
        vec![record(&[("n", int(0))])],
    )
}

#[test]
fn local_block_keeps_the_ordinary_runtime_stage() {
    let e = block(
        "s",
        let_("c", allocate("s"), konst(Const::RefMake, vec![int(1)])),
    );
    assert_eq!(
        infer(&e)
            .expect("external allocation retains its runtime stage")
            .1,
        rt()
    );
}

#[test]
fn local_block_rejects_a_handle_inside_an_aggregate() {
    let e = block("s", record(&[("hidden", allocate("s"))]));
    assert!(
        infer(&e)
            .expect_err("the aggregate carries its local handle")
            .to_string()
            .contains("leaves its local block")
    );
}

#[test]
fn local_block_rejects_a_closure_with_a_deferred_read() {
    let read = konst(
        Const::Storage(Storage::Load(StorageOwner::Local("s".into()), "n".into())),
        vec![var("c")],
    );
    let e = block("s", let_("c", allocate("s"), Term::lam("_", read)));
    assert!(infer(&e).is_err());
}

#[test]
fn local_block_rejects_an_escaping_pure_closure_capturing_a_handle() {
    // The body touches the handle even though its public result is an integer.
    let f = Term::lam("_", let_("_", var("c"), int(0)));
    let e = block("s", let_("c", allocate("s"), f));
    assert!(
        infer(&e)
            .expect_err("the closure captures its local handle")
            .to_string()
            .contains("leaves its local block")
    );
}

#[test]
fn nested_block_checks_the_handle_region_against_the_access() {
    let read = |s: &str| {
        konst(
            Const::Storage(Storage::Load(StorageOwner::Local(s.into()), "n".into())),
            vec![var("c")],
        )
    };
    let nested = |operation| {
        block(
            "outer",
            let_("c", allocate("outer"), block("inner", operation)),
        )
    };
    assert_eq!(
        infer(&nested(read("outer"))).expect("an outer handle is accessible in the inner block"),
        (ty("Int"), Stage::Pure)
    );
    assert!(infer(&nested(read("inner"))).is_err());
}

#[test]
fn one_local_allocation_has_one_element_type() {
    let cell = konst(
        Const::Storage(Storage::Alloc(
            StorageOwner::Local("s".into()),
            Rc::from([("n".into(), StorageFieldMode::Mutable)]),
        )),
        vec![record(&[("n", Term::List(Rc::from([])))])],
    );
    let write = |v| {
        konst(
            Const::Storage(Storage::Store(StorageOwner::Local("s".into()), "n".into())),
            vec![var("c"), Term::List(Rc::from([v]))],
        )
    };
    let program = block(
        "s",
        let_("c", cell, let_("_", write(int(1)), write(Term::bool(true)))),
    );
    assert!(infer(&program).is_err());
}

#[test]
fn region_independent_closure_can_leave_the_block() {
    let program = block("s", let_("c", allocate("s"), Term::lam("_", int(42))));
    assert_eq!(
        infer(&program).expect("the closure is independent").1,
        Stage::Pure
    );
}

#[test]
fn older_storage_cannot_hide_a_younger_closure() {
    let store = konst(
        Const::Storage(Storage::Alloc(
            StorageOwner::Local("outer".into()),
            Rc::from([("f".into(), StorageFieldMode::Mutable)]),
        )),
        vec![record(&[("f", Term::lam("_", int(0)))])],
    );
    let leak = Term::lam("_", let_("_", var("c"), int(0)));
    let write = konst(
        Const::Storage(Storage::Store(
            StorageOwner::Local("outer".into()),
            "f".into(),
        )),
        vec![var("store"), leak],
    );
    let e = block(
        "outer",
        let_(
            "store",
            store,
            block("inner", let_("c", allocate("inner"), write)),
        ),
    );
    assert!(
        infer(&e)
            .expect_err("the outer cell would retain a younger closure")
            .to_string()
            .contains("older storage")
    );
}

#[test]
fn inner_block_preserves_foreign_failure() {
    let bad = block(
        "s",
        let_("c", allocate("s"), konst(Const::Raise, vec![a_err()])),
    );
    let (_, stage) = infer(&bad).expect("typed failure may escape the block");
    let Stage::Runtime(_, errors) = stage else {
        panic!("typed failure escaped the stage")
    };
    assert!(errors.elems.contains_key(&Path::new(T, "A")));
}

#[test]
fn signed_local_closure_keeps_its_hidden_handle() {
    let f = Term::lam("_", let_("_", var("c"), int(0)));
    let sig = mono(Type::fun(ty("Unit"), Stage::Pure, ty("Int")));
    let e = block(
        "s",
        let_("c", allocate("s"), let_sig("f", sig, f, var("f"))),
    );
    assert!(infer(&e).is_err());
}

#[test]
fn a_foreign_effect_cannot_export_the_region_through_its_row() {
    let foreign = Path::new(T, "observe");
    let a = Type::Var(Var::Named("a".into()));
    let mut effects = Row::none();
    effects
        .elems
        .insert(Path::new(T, "Observed"), Rc::from([a.clone()]));
    let mut d = decls();
    d.values.insert(
        foreign.clone(),
        poly(Type::fun(
            a,
            Stage::Runtime(effects, Row::none()),
            ty("Unit"),
        )),
    );
    let body = Term::app(Term::Global(foreign), allocate("s"));
    let e = block("s", body);
    assert!(
        Checker::new(&d)
            .infer_top(&e)
            .expect_err("the foreign row mentions its local region")
            .to_string()
            .contains("leaves its local block")
    );
}

fn with_hidden() -> Decls {
    let mut d = decls();
    d.variants
        .insert(Path::new(T, "Hidden"), vec![("Hide".into(), 1)]);
    d.constructors.insert(
        Path::new(T, "Hide"),
        poly(Type::fun(a(), Stage::Pure, Type::con(T, "Hidden"))),
    );
    d
}

fn hide(value: Term) -> Term {
    Term::app(Term::konst_con(con("Hide", "Hidden", 1)), value)
}

#[test]
fn an_existential_read_after_an_aliased_store_retains_its_local_region() {
    let slot = konst(
        Const::Storage(Storage::Alloc(
            StorageOwner::Local("s".into()),
            Rc::from([("v".into(), StorageFieldMode::Mutable)]),
        )),
        vec![record(&[("v", hide(int(1)))])],
    );
    let write = konst(
        Const::Storage(Storage::Store(StorageOwner::Local("s".into()), "v".into())),
        vec![var("alias"), hide(allocate("s"))],
    );
    let read = konst(
        Const::Storage(Storage::Load(StorageOwner::Local("s".into()), "v".into())),
        vec![var("slot")],
    );
    let e = block(
        "s",
        let_(
            "slot",
            slot,
            let_("alias", var("slot"), let_("_", write, read)),
        ),
    );
    let err = Checker::new(&with_hidden())
        .infer_top(&e)
        .expect_err("the alias points to the cell with the hidden handle");
    assert!(err.to_string().contains("leaves its local block"), "{err}");
}

#[test]
fn a_state_tuple_cannot_carry_a_region_handle_into_an_older_mutable_binding() {
    // The region body returns its ordinary result plus the new value of the
    // mutable binding owned by its caller (the SSA translation in mutation.rs).
    let updated = let_sig(
        "hidden",
        mono(Type::con(T, "Hidden")),
        hide(allocate("s")),
        tuple(vec![int(1), var("hidden")]),
    );
    let e = block("s", updated);
    let err = Checker::new(&with_hidden())
        .infer_top(&e)
        .expect_err("the outer mutable binding retains the existential payload");
    assert!(err.to_string().contains("leaves its local block"), "{err}");
}

#[test]
fn exclusive_storage_wraps_owned_and_rejects_local_escapes() {
    let owned = konst(
        Const::Storage(Storage::Alloc(
            StorageOwner::Exclusive,
            Rc::from([
                ("name".into(), StorageFieldMode::Plain),
                ("n".into(), StorageFieldMode::Mutable),
            ]),
        )),
        vec![record(&[("name", Term::string("ok")), ("n", int(1))])],
    );
    let write = konst(
        Const::Storage(Storage::Store(StorageOwner::Exclusive, "n".into())),
        vec![var("c"), int(2)],
    );
    let read = konst(
        Const::Storage(Storage::Load(StorageOwner::Exclusive, "n".into())),
        vec![var("c")],
    );
    let e = let_("c", owned, let_("_", write, read));
    assert_eq!(
        infer(&e).expect("Owned read/write checks"),
        (ty("Int"), rt())
    );

    // Pure field projection reads plain slots of confined storage, not mutable slots.
    let confined = konst(
        Const::Storage(Storage::Alloc(
            StorageOwner::Confined,
            Rc::from([
                ("name".into(), StorageFieldMode::Plain),
                ("n".into(), StorageFieldMode::Mutable),
            ]),
        )),
        vec![record(&[("name", Term::string("ok")), ("n", int(1))])],
    );
    let ok = let_(
        "c",
        confined.clone(),
        Term::Field(Rc::new(var("c")), "name".into()),
    );
    assert_eq!(
        infer(&ok).expect("plain slot projects"),
        (ty("String"), rt())
    );
    let bad = let_("c", confined, Term::Field(Rc::new(var("c")), "n".into()));
    assert!(infer(&bad).is_err());

    // Local closures cannot escape into Owned storage.
    let store = konst(
        Const::Storage(Storage::Alloc(
            StorageOwner::Exclusive,
            Rc::from([("f".into(), StorageFieldMode::Mutable)]),
        )),
        vec![record(&[("f", Term::lam("_", int(0)))])],
    );
    let leak = Term::lam("_", let_("_", var("c"), int(0)));
    let write_leak = konst(
        Const::Storage(Storage::Store(StorageOwner::Exclusive, "f".into())),
        vec![var("store"), leak],
    );
    let escape = let_(
        "store",
        store,
        block("inner", let_("c", allocate("inner"), write_leak)),
    );
    assert!(
        infer(&escape)
            .expect_err("Owned cell cannot capture a local closure")
            .to_string()
            .contains("older storage")
    );
}

fn alloc(owner: StorageOwner, field: &str, value: Term) -> Term {
    konst(
        Const::Storage(Storage::Alloc(
            owner,
            Rc::from([(field.into(), StorageFieldMode::Mutable)]),
        )),
        vec![record(&[(field, value)])],
    )
}

/// A closed record type of one mutable slot of `value`.
fn mutable_record(field: &str, value: Type) -> Type {
    let slot = Type::app(Type::con("$storage", "Mutable"), value);
    Type::Record(Fields {
        fields: [(field.into(), slot)].into(),
        tail: None,
        excluded: BTreeSet::new(),
    })
}

#[test]
fn exclusive_storage_holds_no_shared_mutable_storage() {
    let cell = || alloc(StorageOwner::Confined, "x", int(1));
    let aliased = let_(
        "c",
        cell(),
        alloc(StorageOwner::Exclusive, "inner", var("c")),
    );
    rejected_by(infer(&aliased), "Owned");
    let reference = konst(Const::RefMake, vec![int(1)]);
    rejected_by(
        infer(&alloc(StorageOwner::Exclusive, "r", reference)),
        "Owned",
    );
    let nested = alloc(
        StorageOwner::Exclusive,
        "child",
        alloc(StorageOwner::Exclusive, "n", int(1)),
    );
    assert!(infer(&nested).is_ok(), "a nested owner is moved in");

    // A generic owner instantiated over a mutable record forms a shared one.
    let wrap = Term::lam("x", alloc(StorageOwner::Exclusive, "v", var("x")));
    let generic = let_("wrap", wrap, Term::app(var("wrap"), cell()));
    rejected_by(infer(&generic), "Owned");
    let wrap = Term::lam("x", alloc(StorageOwner::Exclusive, "v", var("x")));
    assert!(infer(&let_("wrap", wrap, Term::app(var("wrap"), int(1)))).is_ok());

    // A written type cannot name one either.
    let cell = mutable_record("x", ty("Int"));
    let owner = Type::app(Type::con("Prelude", "Owned"), mutable_record("inner", cell));
    let signature = mono(Type::Fun(Rc::new(owner), Stage::Pure, Rc::new(ty("Int"))));
    rejected_by(check(&Term::lam("_", int(0)), &signature), "Owned");
}

fn owned_counter() -> Term {
    konst(
        Const::Storage(Storage::Alloc(
            StorageOwner::Exclusive,
            Rc::from([("n".into(), StorageFieldMode::Mutable)]),
        )),
        vec![record(&[("n", int(0))])],
    )
}

fn lend(region: &str, view: &str, body: Term) -> Term {
    let_(
        "c",
        owned_counter(),
        konst(
            Const::Storage(Storage::Borrow(region.into())),
            vec![var("c"), Term::lam(view, body)],
        ),
    )
}

#[test]
fn borrow_rejects_a_returned_closure_over_its_view() {
    let read = konst(
        Const::Storage(Storage::Load(StorageOwner::Local("s".into()), "n".into())),
        vec![var("v")],
    );
    let write = konst(
        Const::Storage(Storage::Store(StorageOwner::Local("s".into()), "n".into())),
        vec![var("v"), int(7)],
    );
    let touch = let_("_", var("v"), int(0));
    for body in [read.clone(), write, touch] {
        let err = infer(&lend("s", "v", Term::lam("_", body)))
            .expect_err("the returned closure holds the loan")
            .to_string();
        assert!(err.contains("leaves its borrow"), "{err}");
    }
    let (t, _) = infer(&lend("s", "v", read)).expect("a scalar read leaves the loan");
    assert_eq!(t, ty("Int"));
}
