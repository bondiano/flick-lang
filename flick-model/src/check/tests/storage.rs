use super::*;
use crate::syntax::{Storage, StorageOwner};
use flick_ir::StorageFieldMode;

pub(super) fn block(region: &str, body: Term) -> Term {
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
        Stage::Runtime(Row::alloc(), Row::none())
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
        (ty("Int"), Stage::Runtime(Row::state(), Row::none()))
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
        (ty("String"), Stage::Runtime(Row::alloc(), Row::none()))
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

pub(super) fn alloc(owner: StorageOwner, field: &str, value: Term) -> Term {
    konst(
        Const::Storage(Storage::Alloc(
            owner,
            Rc::from([(field.into(), StorageFieldMode::Mutable)]),
        )),
        vec![record(&[(field, value)])],
    )
}

/// A closed record type of one mutable slot of `value`.
pub(super) fn mutable_record(field: &str, value: Type) -> Type {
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

pub(super) fn owned_counter() -> Term {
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
            Const::Storage(Storage::Borrow(region.into(), true)),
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

pub(super) fn load(region: &str, view: &str) -> Term {
    konst(
        Const::Storage(Storage::Load(
            StorageOwner::Local(region.into()),
            "n".into(),
        )),
        vec![var(view)],
    )
}

pub(super) fn store(region: &str, view: &str, value: Term) -> Term {
    konst(
        Const::Storage(Storage::Store(
            StorageOwner::Local(region.into()),
            "n".into(),
        )),
        vec![var(view), value],
    )
}

const EXCLUSIVE: [bool; 2] = [true, true];
const SHARED_INSIDE: [bool; 2] = [true, false];

/// `c` lent as `o` in region `s`, and inside its callback `d` as `i` in `t`;
/// each loan exclusive or shared as `exclusive` says.
fn nested(exclusive: [bool; 2], inner: Term, outer: impl FnOnce(Term) -> Term) -> Term {
    let_(
        "c",
        owned_counter(),
        let_(
            "d",
            owned_counter(),
            konst(
                Const::Storage(Storage::Borrow("s".into(), exclusive[0])),
                vec![
                    var("c"),
                    Term::lam(
                        "o",
                        outer(konst(
                            Const::Storage(Storage::Borrow("t".into(), exclusive[1])),
                            vec![var("d"), Term::lam("i", inner)],
                        )),
                    ),
                ],
            ),
        ),
    )
}

#[test]
fn nested_loans_step_every_enclosing_view() {
    let writes = let_(
        "_",
        store("t", "i", int(2)),
        let_("_", store("s", "o", load("t", "i")), load("s", "o")),
    );
    let (t, _) = infer(&nested(EXCLUSIVE, writes, |call| call)).expect("both views are live");
    assert_eq!(t, ty("Int"));
    let (t, _) = infer(&nested(EXCLUSIVE, Term::lam("_", load("s", "o")), |call| {
        let_("read", call, Term::app(var("read"), Term::unit()))
    }))
    .expect("a closure over the outer view stays inside the outer loan");
    assert_eq!(t, ty("Int"));
}

#[test]
fn nested_loans_keep_each_view_inside_its_own_loan() {
    let inner_out = nested(EXCLUSIVE, Term::lam("_", load("t", "i")), |call| call);
    let outer_out = nested(EXCLUSIVE, Term::lam("_", load("s", "o")), |call| call);
    for (escape, region) in [(inner_out, "t"), (outer_out, "s")] {
        let err = infer(&escape)
            .expect_err("a view leaves its loan")
            .to_string();
        assert!(
            err.contains(&format!("region `{region}` leaves its borrow")),
            "{err}"
        );
    }
}

#[test]
fn shared_loans_read_the_views_around_them() {
    let (t, _) = infer(&nested(SHARED_INSIDE, load("s", "o"), |call| call))
        .expect("a shared callback reads the exclusive view around it");
    assert_eq!(t, ty("Int"));
    // a write of the outer callback between two shared reads
    let between = |call: Term| {
        let_(
            "a",
            call.clone(),
            let_("_", store("s", "o", int(5)), let_("b", call, var("b"))),
        )
    };
    assert!(infer(&nested(SHARED_INSIDE, load("s", "o"), between)).is_ok());
    // a block of the callback's own is its to write, the reads go on in it
    let modes = Rc::from([("n".into(), StorageFieldMode::Mutable)]);
    let alloc = konst(
        Const::Storage(Storage::Alloc(StorageOwner::Local("u".into()), modes)),
        vec![record(&[("n", load("s", "o"))])],
    );
    let body = let_(
        "x",
        alloc,
        let_("_", store("u", "x", load("s", "o")), load("u", "x")),
    );
    let block = konst(
        Const::Storage(Storage::Block("u".into())),
        vec![Term::lam("_", body)],
    );
    assert!(infer(&nested(SHARED_INSIDE, block, |call| call)).is_ok());
}

#[test]
fn shared_loans_change_nothing_and_read_only_plain_fields_of_their_views() {
    let cases = [
        (
            SHARED_INSIDE,
            store("s", "o", int(1)),
            "changes nothing around it",
        ),
        (SHARED_INSIDE, load("t", "i"), "plain fields alone"),
        (SHARED_INSIDE, store("t", "i", int(1)), "plain fields alone"),
        ([false, false], load("s", "o"), "plain fields alone"),
    ];
    for (loans, body, message) in cases {
        let err = infer(&nested(loans, body, |call| call))
            .expect_err("a shared loan reads only the exclusive views around it")
            .to_string();
        assert!(err.contains(message), "{err}");
    }
}

/// A lease of a buffer pool slot of three `Int`s, held by the scope `t`.
fn lease() -> Type {
    [
        Type::con("$test", "t"),
        Type::con("Buffer", "Managed"),
        Type::con("Buffer", "Size3"),
        ty("Int"),
    ]
    .into_iter()
    .fold(Type::con("BufferPool", "Lease"), Type::app)
}

fn lend_lease(callback: Term) -> Term {
    Term::lam(
        "l",
        konst(
            Const::Storage(Storage::Borrow("u".into(), true)),
            vec![var("l"), callback],
        ),
    )
}

#[test]
fn a_lease_lends_its_slot_for_the_callback_alone() {
    let signature = mono(Type::Fun(Rc::new(lease()), Stage::Pure, Rc::new(ty("Int"))));
    check(&lend_lease(Term::lam("v", int(0))), &signature).expect("a scalar leaves the loan");
    let escape = check(&lend_lease(Term::lam("v", var("v"))), &signature)
        .expect_err("the slot leaves its loan")
        .to_string();
    assert!(escape.contains("leaves its borrow"), "{escape}");
}
