use super::*;
use proptest::prelude::*;

const BOX: usize = 0;
const LIST: usize = 1;
const COUNTER: usize = 2;
const CELL: usize = 3;
const TREE: usize = 4;
const NEST: usize = 5;
const ROSE: usize = 6;
const STORE: usize = 7;
const DEFERRED: usize = 8;

/// `Box a = Box a`, `List a = Nil | Cons a (List a)`, the record
/// `Counter = { id; mut count }`, an opaque `Cell a = { atomic value : a }`,
/// `Tree a = Leaf | Node (Tree a) a (Tree a)`, the growing
/// `Nest a = Done | More a (Nest (List a))`, `Rose a = Rose a (List (Rose a))`
/// and an opaque `Store` over a cell.
fn sample() -> Env {
    let v0 = || Ty::Var(0);
    let ctors = vec![
        vec![vec![v0()]],
        vec![vec![], vec![v0(), Ty::Adt(LIST, vec![v0()])]],
        vec![vec![Ty::prod(
            Ty::field(Slot::Plain, Ty::Scalar),
            Ty::field(Slot::Mutable, Ty::Scalar),
        )]],
        vec![vec![Ty::field(Slot::Atomic, v0())]],
        vec![
            vec![],
            vec![Ty::Adt(TREE, vec![v0()]), v0(), Ty::Adt(TREE, vec![v0()])],
        ],
        vec![
            vec![],
            vec![v0(), Ty::Adt(NEST, vec![Ty::Adt(LIST, vec![v0()])])],
        ],
        vec![vec![v0(), Ty::Adt(LIST, vec![Ty::Adt(ROSE, vec![v0()])])]],
        vec![vec![Ty::Cell]],
        // `Deferred e a`: stores either a shared `a` or a shared error from `e`.
        vec![
            vec![Ty::field(Slot::Atomic, Ty::Var(1))],
            vec![Ty::field(Slot::Atomic, v0())],
        ],
    ];
    let mut env = Env {
        contracts: vec![Vec::new(); ctors.len()],
        ctors,
    };
    let all = |_: usize| true;
    env.contracts[CELL] = env.derive_contracts(&all, CELL, 1);
    env.contracts[STORE] = env.derive_contracts(&all, STORE, 0);
    env.contracts[DEFERRED] = env.derive_contracts(&all, DEFERRED, 2);
    env
}

/// An importer of `Cell`, `Store`, and `Deferred`, which sees only their contracts.
fn importer(n: usize) -> bool {
    n != CELL && n != STORE && n != DEFERRED
}

fn verdicts(env: &Env, ty: &Ty) -> [bool; 3] {
    [Class::Send, Class::Share, Class::Frozen].map(|c| env.derive_closed(&importer, c, ty))
}

fn adt(n: usize, arg: Ty) -> Ty {
    Ty::Adt(n, vec![arg])
}

#[test]
#[allow(clippy::too_many_lines)]
fn derivation_matrix() {
    let env = sample();
    let counter = Ty::Adt(COUNTER, vec![]);
    let point = Ty::prod(
        Ty::field(Slot::Plain, Ty::Scalar),
        Ty::field(Slot::Plain, Ty::Scalar),
    );
    let hits = Ty::prod(
        Ty::field(Slot::Atomic, Ty::Scalar),
        Ty::field(Slot::Plain, Ty::Scalar),
    );
    let mixed = Ty::prod(
        Ty::field(Slot::Atomic, Ty::Scalar),
        Ty::field(Slot::Mutable, Ty::Scalar),
    );
    let owned_counter = Ty::owned(Ty::prod(
        Ty::field(Slot::Plain, Ty::Scalar),
        Ty::field(Slot::Mutable, Ty::Scalar),
    ));
    // [Send, Share, DeepImmutable]
    let cases: Vec<(&str, Ty, [bool; 3])> = vec![
        ("scalar", Ty::Scalar, [true, true, true]),
        ("record of plain fields", point.clone(), [true, true, true]),
        ("recursive tree", adt(TREE, point), [true, true, true]),
        ("tree of cells", adt(TREE, Ty::Cell), [false, false, false]),
        (
            "same wrapper, plain payload",
            adt(BOX, Ty::Scalar),
            [true, true, true],
        ),
        (
            "same wrapper, mutable payload",
            adt(BOX, counter.clone()),
            [false, false, false],
        ),
        (
            "list of lists",
            adt(LIST, adt(LIST, Ty::Scalar)),
            [true, true, true],
        ),
        ("atomic and plain fields", hits, [true, true, false]),
        ("atomic and mutable fields", mixed, [false, false, false]),
        (
            "owned record with a mutable field",
            owned_counter.clone(),
            [true, false, false],
        ),
        (
            "list of owners",
            adt(LIST, owned_counter.clone()),
            [true, false, false],
        ),
        (
            "atomic slot of an owner",
            Ty::field(Slot::Atomic, owned_counter),
            [false, false, false],
        ),
        ("empty error row", Ty::ErrRow(vec![]), [true, true, true]),
        (
            "error row of plain payloads",
            Ty::ErrRow(vec![Ty::Scalar, Ty::prod(Ty::Scalar, Ty::Scalar)]),
            [true, true, true],
        ),
        (
            "error row with a cell payload",
            Ty::ErrRow(vec![Ty::Scalar, Ty::Cell]),
            [false, false, false],
        ),
        (
            "opaque deferred with plain error row",
            Ty::Adt(DEFERRED, vec![Ty::ErrRow(vec![Ty::Scalar]), Ty::Scalar]),
            [true, true, false],
        ),
        (
            "opaque deferred with cell error payload",
            Ty::Adt(DEFERRED, vec![Ty::ErrRow(vec![Ty::Cell]), Ty::Scalar]),
            [false, false, false],
        ),
        (
            "affine value",
            Ty::restricted(Ty::Scalar),
            [true, false, true],
        ),
        (
            "rose tree, a type inside itself",
            adt(ROSE, Ty::Scalar),
            [true, true, true],
        ),
        (
            "growing payload",
            adt(NEST, Ty::Scalar),
            [false, false, false],
        ),
        (
            "opaque cell of a list",
            adt(CELL, adt(LIST, Ty::Scalar)),
            [true, true, false],
        ),
        (
            "opaque cell of an affine value",
            adt(CELL, Ty::restricted(Ty::Scalar)),
            [false, false, false],
        ),
        (
            "opaque store over a cell",
            Ty::Adt(STORE, vec![]),
            [false, false, false],
        ),
    ];
    for (name, ty, expected) in cases {
        assert_eq!(verdicts(&env, &ty), expected, "{name}: {ty:?}");
    }
}

/// Code is never `DeepImmutable`, and `Send` or `Share` only under `^{}`
/// with captures that have the class.
#[test]
fn code_matrix() {
    let env = sample();
    // [Send, Share, DeepImmutable]
    let cases: [(&str, Ty, [bool; 3]); 4] = [
        ("function", Ty::Comp, [false, false, false]),
        (
            "function under `^{}`",
            Ty::Closed(Box::new(Ty::Scalar)),
            [true, true, false],
        ),
        (
            "function under `^{}` capturing a cell",
            Ty::Closed(Box::new(Ty::Cell)),
            [false, false, false],
        ),
        (
            "record holding a function",
            Ty::field(Slot::Plain, Ty::Comp),
            [false, false, false],
        ),
    ];
    for (name, ty, expected) in cases {
        assert_eq!(verdicts(&env, &ty), expected, "{name}: {ty:?}");
    }
}

#[test]
fn contracts_come_from_the_representation() {
    let env = sample();
    assert_eq!(
        env.contracts[CELL],
        vec![
            Contract {
                class: Class::Send,
                needs: vec![Class::Share]
            },
            Contract {
                class: Class::Share,
                needs: vec![Class::Share]
            },
        ]
    );
    assert!(env.contracts[STORE].is_empty());
    let all = |_: usize| true;
    let boxed = env.derive_contracts(&all, BOX, 1);
    assert_eq!(boxed.len(), 3);
    assert!(boxed.iter().all(|c| c.needs == vec![c.class]));
}

#[test]
fn givens_imply_capabilities() {
    let env = sample();
    let check = |givens: Vec<Given>, class: Class| {
        let givens = [givens];
        let scope = Scope {
            visible: &importer,
            givens: &givens,
        };
        env.derive(
            &scope,
            FUEL,
            &mut Vec::new(),
            class,
            false,
            &adt(LIST, Ty::Var(0)),
        )
    };
    assert!(check(vec![Given::Class(Class::Share)], Class::Send));
    assert!(check(vec![Given::Class(Class::Frozen)], Class::Send));
    assert!(!check(vec![Given::Class(Class::Frozen)], Class::Share));
    assert!(check(
        vec![Given::Class(Class::Frozen), Given::Dup],
        Class::Share
    ));
    assert!(!check(vec![Given::Class(Class::Send)], Class::Share));
    assert!(!check(vec![Given::Dup], Class::Frozen));
}

#[test]
fn a_forged_contract_accepts_a_value_that_lacks_the_class() {
    let mut env = sample();
    env.contracts[STORE] = vec![Contract {
        class: Class::Send,
        needs: Vec::new(),
    }];
    let store = Ty::Adt(STORE, vec![]);
    let value = Val::Ctor(0, vec![Val::Cell]);
    assert!(env.derive_closed(&importer, Class::Send, &store));
    assert!(env.has_ty(&value, &store));
    assert!(!sendable(&value));
}

/// A claim over a covering body stands only if that body derives it: an
/// atomic slot is `Share` over a `Share` payload but never `DeepImmutable`,
/// and a cell is not `Send`, while every derived contract is valid.
#[test]
fn a_claimed_contract_must_hold_of_its_covering_body() {
    let env = sample();
    let all = |_: usize| true;
    let claim = |class, needs: Vec<Class>| Contract { class, needs };
    assert!(env.contract_valid(&all, CELL, &claim(Class::Share, vec![Class::Share])));
    assert!(!env.contract_valid(&all, CELL, &claim(Class::Share, vec![Class::Send])));
    assert!(!env.contract_valid(&all, CELL, &claim(Class::Frozen, vec![Class::Frozen])));
    assert!(!env.contract_valid(&all, STORE, &claim(Class::Send, Vec::new())));
    assert!(!env.contract_valid(&importer, CELL, &claim(Class::Share, vec![Class::Share])));
    for (n, arity) in [
        (BOX, 1),
        (LIST, 1),
        (COUNTER, 0),
        (CELL, 1),
        (TREE, 1),
        (ROSE, 1),
    ] {
        for contract in env.derive_contracts(&all, n, arity) {
            assert!(env.contract_valid(&all, n, &contract), "{n}: {contract:?}");
        }
    }
}

/// Values of the closed type `ty`, at most `depth` constructors deep.
fn values(env: &Env, ty: &Ty, depth: usize) -> Vec<Val> {
    const CAP: usize = 16;
    let mut out = match ty {
        Ty::Scalar => vec![Val::Scalar],
        Ty::Comp => vec![Val::Comp],
        Ty::Closed(t) => values(env, t, depth)
            .into_iter()
            .map(|v| Val::Closed(Box::new(v)))
            .collect(),
        Ty::Cell => vec![Val::Cell],
        Ty::Unit => vec![Val::Unit],
        Ty::Field(slot, t) => values(env, t, depth)
            .into_iter()
            .map(|v| Val::Field(*slot, Box::new(v)))
            .collect(),
        Ty::Owned(t) => values(env, t, depth)
            .into_iter()
            .map(|v| Val::Owned(Box::new(v)))
            .collect(),
        Ty::Restricted(t) => values(env, t, depth)
            .into_iter()
            .map(|v| Val::Resource(Box::new(v)))
            .collect(),
        Ty::ErrRow(es) => es
            .iter()
            .enumerate()
            .flat_map(|(i, e)| {
                values(env, e, depth)
                    .into_iter()
                    .map(move |v| Val::Err(i, Box::new(v)))
            })
            .collect(),
        Ty::Prod(a, b) => {
            let bs = values(env, b, depth);
            values(env, a, depth)
                .into_iter()
                .flat_map(|va| {
                    bs.iter()
                        .map(move |vb| Val::Prod(Box::new(va.clone()), Box::new(vb.clone())))
                })
                .collect()
        }
        Ty::Adt(n, args) if depth > 0 => env.ctors[*n]
            .iter()
            .enumerate()
            .flat_map(|(j, fields)| {
                let mut rows = vec![Vec::new()];
                for f in fields {
                    let vs = values(env, &f.subst(args), depth - 1);
                    rows = rows
                        .iter()
                        .flat_map(|row| {
                            vs.iter().map(move |v| {
                                let mut row = row.clone();
                                row.push(v.clone());
                                row
                            })
                        })
                        .take(CAP)
                        .collect();
                }
                rows.into_iter().map(move |ws| Val::Ctor(j, ws))
            })
            .collect(),
        // a type variable has no values, and the depth is spent
        Ty::Var(_) | Ty::Adt(..) => Vec::new(),
    };
    out.truncate(CAP);
    out
}

fn slot() -> impl Strategy<Value = Slot> {
    prop_oneof![Just(Slot::Plain), Just(Slot::Mutable), Just(Slot::Atomic)]
}

fn ty() -> impl Strategy<Value = Ty> {
    let leaf = prop_oneof![
        Just(Ty::Scalar),
        Just(Ty::Comp),
        Just(Ty::Cell),
        Just(Ty::Unit),
        Just(Ty::Adt(COUNTER, vec![])),
        Just(Ty::Adt(STORE, vec![])),
    ];
    leaf.prop_recursive(4, 24, 2, |inner| {
        prop_oneof![
            (slot(), inner.clone()).prop_map(|(s, t)| Ty::field(s, t)),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| Ty::prod(a, b)),
            inner.clone().prop_map(Ty::owned),
            inner.clone().prop_map(Ty::restricted),
            inner.clone().prop_map(|t| Ty::Closed(Box::new(t))),
            prop::collection::vec(inner.clone(), 0..=3).prop_map(Ty::ErrRow),
            (inner.clone(), inner.clone())
                .prop_map(|(e, a)| Ty::Adt(DEFERRED, vec![Ty::ErrRow(vec![e]), a])),
            (
                prop::sample::select(vec![BOX, LIST, CELL, TREE, ROSE]),
                inner
            )
                .prop_map(|(n, t)| adt(n, t)),
        ]
    })
}

proptest! {
    /// A derived class holds of every value of the type.
    #[test]
    fn derived_capabilities_hold_of_values(ty in ty()) {
        let env = sample();
        let vs = values(&env, &ty, 3);
        for v in &vs {
            prop_assert!(env.has_ty(v, &ty), "{v:?} is not a {ty:?}");
        }
        for class in [Class::Send, Class::Share, Class::Frozen] {
            if env.derive_closed(&importer, class, &ty) {
                for v in &vs {
                    prop_assert!(class.holds(v), "{class:?} derived for {ty:?} but not of {v:?}");
                }
            }
        }
    }

    /// The implications the derivation uses between capabilities.
    #[test]
    fn capabilities_imply_each_other(ty in ty()) {
        let env = sample();
        for v in values(&env, &ty, 3) {
            prop_assert!(!shareable(&v) || sendable(&v));
            prop_assert!(!frozen(&v) || sendable(&v));
            prop_assert!(!(frozen(&v) && duplicable(&v)) || shareable(&v));
        }
    }
}
