use flick_ir::{
    Arm, Constraint, Dict, ExprKind, IrType, Param, Pat, Stage, Stmt, StorageExpr, StorageOp,
    StorageOwner, TypeInterner,
};

use super::{assert_cbor_round_trip, base_origins, mk_expr, mk_lit_int, mk_value};
use crate::ir::identity::canonical_body;

#[test]
fn existential_witness_shadowing_and_nested_or_pattern_invariants() {
    let mut interner = TypeInterner::new();
    let origins = base_origins("Synthetic");

    let mut exists_item = |outer: &str, inner: &str, chosen: &str| {
        let contract = interner.named("Synthetic", "Sig", Vec::new());
        let witness_ty = interner.named(format!("$exists:{chosen}"), "T", Vec::new());
        let inner_exists = interner.intern(IrType::Exists {
            binder: inner.to_owned(),
            contract: contract.clone(),
            body: witness_ty,
        });
        let outer_exists = interner.intern(IrType::Exists {
            binder: outer.to_owned(),
            contract,
            body: inner_exists,
        });
        mk_value("ex", Vec::new(), Some(outer_exists), mk_lit_int(0))
    };
    let ex_inner_a = canonical_body(&exists_item("K", "K", "K"), &origins).expect("shadowed");
    let ex_inner_b =
        canonical_body(&exists_item("Outer", "Inner", "Inner"), &origins).expect("renamed");
    let ex_outer =
        canonical_body(&exists_item("Outer", "Inner", "Outer"), &origins).expect("outer");
    assert_cbor_round_trip(&ex_inner_a);
    assert_eq!(ex_inner_a.bytes(), ex_inner_b.bytes());
    assert_ne!(ex_inner_a.hash(), ex_outer.hash());

    for bad_pat in [
        Pat::Or(Vec::new()),
        Pat::Or(vec![Pat::Bind("x".to_owned()), Pat::Bind("y".to_owned())]),
        Pat::Or(vec![
            Pat::Tuple(vec![Pat::Bind("x".to_owned()), Pat::Bind("x".to_owned())]),
            Pat::Bind("x".to_owned()),
        ]),
    ] {
        let bad = mk_value(
            "bad_or",
            Vec::new(),
            None,
            mk_expr(ExprKind::Match(
                Box::new(mk_lit_int(0)),
                vec![Arm {
                    pat: bad_pat,
                    binder_types: Vec::new(),
                    guard: None,
                    body: mk_lit_int(1),
                }],
            )),
        );
        assert!(canonical_body(&bad, &origins).is_none());
    }

    let nested_or = |x: &str, y: &str, swap_alt: bool| {
        let alt0 = Pat::Tuple(vec![Pat::Bind(x.to_owned()), Pat::Bind(y.to_owned())]);
        let (first_alt1, second_alt1) = if swap_alt { (x, y) } else { (y, x) };
        let alt1 = Pat::Tuple(vec![
            Pat::Or(vec![
                Pat::Bind(first_alt1.to_owned()),
                Pat::Bind(first_alt1.to_owned()),
            ]),
            Pat::Bind(second_alt1.to_owned()),
        ]);
        mk_value(
            "nested_or",
            Vec::new(),
            None,
            mk_expr(ExprKind::Match(
                Box::new(mk_lit_int(0)),
                vec![Arm {
                    pat: Pat::Or(vec![alt0, alt1]),
                    binder_types: Vec::new(),
                    guard: None,
                    body: mk_expr(ExprKind::Tuple(vec![
                        mk_expr(ExprKind::Local(x.to_owned())),
                        mk_expr(ExprKind::Local(y.to_owned())),
                    ])),
                }],
            )),
        )
    };
    let no_a = canonical_body(&nested_or("x", "y", false), &origins).expect("nested or a");
    let no_b = canonical_body(&nested_or("p", "q", false), &origins).expect("nested or b");
    let no_swap = canonical_body(&nested_or("x", "y", true), &origins).expect("nested or swap");
    assert_cbor_round_trip(&no_a);
    assert_eq!(no_a.bytes(), no_b.bytes());
    assert_ne!(no_a.hash(), no_swap.hash());
}

#[test]
fn unbound_refs_do_not_have_an_identity() {
    let origins = base_origins("Synthetic");

    let unbound_loop = mk_value(
        "ul",
        Vec::new(),
        None,
        mk_expr(ExprKind::LoopExit {
            id: "$missing".to_owned(),
            value: None,
        }),
    );
    assert!(canonical_body(&unbound_loop, &origins).is_none());

    let unbound_region = mk_value(
        "ur",
        Vec::new(),
        None,
        mk_expr(ExprKind::Storage(Box::new(StorageExpr {
            evidence: None,
            op: StorageOp::ArrayMake {
                owner: StorageOwner::Local("ghost".to_owned()),
            },
            operands: vec![mk_lit_int(1), mk_lit_int(0)],
        }))),
    );
    assert!(canonical_body(&unbound_region, &origins).is_none());

    let unbound_within = mk_value(
        "uw",
        Vec::new(),
        None,
        mk_expr(ExprKind::Within(
            "missing_owner".to_owned(),
            Box::new(mk_lit_int(0)),
        )),
    );
    assert!(canonical_body(&unbound_within, &origins).is_none());
}

#[test]
fn region_param_linkage_and_polymorphic_local_fun_invariants() {
    let mut interner = TypeInterner::new();
    let origins = base_origins("Synthetic");
    let mut region_param_choice = |r1: &str, r2: &str, chosen: &str| {
        let body = mk_expr(ExprKind::Storage(Box::new(StorageExpr {
            evidence: None,
            op: StorageOp::RegionParam {
                region: chosen.to_owned(),
            },
            operands: vec![mk_expr(ExprKind::Storage(Box::new(StorageExpr {
                evidence: None,
                op: StorageOp::ArrayMake {
                    owner: StorageOwner::Local(chosen.to_owned()),
                },
                operands: vec![mk_lit_int(1), mk_lit_int(0)],
            })))],
        })));
        mk_value(
            "rp",
            vec![r1.to_owned(), r2.to_owned()],
            Some(interner.var(chosen)),
            body,
        )
    };
    let rp_first_a = canonical_body(&region_param_choice("s1", "s2", "s1"), &origins).expect("rp1");
    let rp_first_b = canonical_body(&region_param_choice("a", "b", "a"), &origins).expect("rp1b");
    let rp_second = canonical_body(&region_param_choice("s1", "s2", "s2"), &origins).expect("rp2");
    assert_cbor_round_trip(&rp_first_a);
    assert_eq!(rp_first_a.bytes(), rp_first_b.bytes());
    assert_ne!(rp_first_a.hash(), rp_second.hash());

    let mut poly_fun = |tp: &str, d: &str, f: &str, x: &str| {
        let tv = interner.var(tp);
        let fun_ty = interner.fun(tv.clone(), Stage::Pure, tv.clone());
        let constraint = Constraint {
            module: "Synthetic".to_owned(),
            class: "Eq".to_owned(),
            args: vec![tv.clone()],
            quantified: None,
        };
        mk_value(
            "pf",
            Vec::new(),
            None,
            mk_expr(ExprKind::Block(
                vec![Stmt::Fun {
                    name: f.to_owned(),
                    rec: false,
                    type_params: vec![tp.to_owned()],
                    dicts: vec![d.to_owned()],
                    dict_constraints: vec![constraint],
                    ty: Some(fun_ty),
                    value: mk_expr(ExprKind::Lambda {
                        params: vec![Param {
                            pat: Pat::Bind(x.to_owned()),
                            stage: Stage::Pure,
                            ty: Some(tv),
                            binder_types: Vec::new(),
                        }],
                        body: Box::new(mk_expr(ExprKind::Dicts(
                            Box::new(mk_expr(ExprKind::Local(x.to_owned()))),
                            vec![Dict::Given(d.to_owned())],
                        ))),
                    }),
                }],
                Box::new(mk_expr(ExprKind::Local(f.to_owned()))),
            )),
        )
    };
    let pf_a = canonical_body(&poly_fun("a", "$d0", "f", "x"), &origins).expect("pf_a");
    let pf_b = canonical_body(&poly_fun("t", "$dict", "g", "y"), &origins).expect("pf_b");
    assert_cbor_round_trip(&pf_a);
    assert_eq!(pf_a.bytes(), pf_b.bytes());
}
