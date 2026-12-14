use std::rc::Rc;
use std::slice::from_ref;

use super::tests::{add_instance, base_decls, data, p, ty, var};
use super::*;
use crate::decls::{Class, Fundep};
use crate::types::{Kind, Type, Var};

pub(super) fn add_fd_class(
    d: &mut Decls,
    name: &str,
    params: &[(&str, Kind)],
    supers: Vec<Type>,
    fundeps: Vec<Fundep>,
    methods: Vec<Name>,
) {
    d.params
        .insert(p(name), params.iter().map(|(_, k)| k.clone()).collect());
    d.classes.insert(
        p(name),
        Class {
            params: params.iter().map(|(n, _)| Name::from(*n)).collect(),
            supers,
            fundeps,
            methods,
        },
    );
}

pub(super) fn add_data(d: &mut Decls, name: &str, kinds: Vec<Kind>) {
    d.params.insert(p(name), kinds);
    d.variants.insert(p(name), vec![(Name::from(name), 0)]);
}

pub(super) fn quant_c(
    vars: &[(&str, Kind)],
    premises: Vec<Constraint>,
    head: Constraint,
) -> ContextConstraint {
    ContextConstraint::Quant(QuantConstraint::new(
        vars.iter()
            .map(|(n, k)| (Name::from(*n), k.clone()))
            .collect(),
        premises,
        head,
    ))
}

fn quant_ty(vars: &[(&str, Kind)], premises: Vec<Constraint>, head: Constraint) -> Type {
    QuantConstraint::new(
        vars.iter()
            .map(|(n, k)| (Name::from(*n), k.clone()))
            .collect(),
        premises,
        head,
    )
    .to_dict_type()
}

fn fd(from: &[usize], to: &[usize]) -> Fundep {
    Fundep {
        from: from.to_vec(),
        to: to.to_vec(),
    }
}

fn ty_params<'a>(names: &[&'a str]) -> Vec<(&'a str, Kind)> {
    names.iter().map(|n| (*n, Kind::Type)).collect()
}

fn add_fd_base_classes(d: &mut Decls) {
    add_fd_class(d, "P", &ty_params(&["x"]), vec![], vec![], vec![]);
    add_fd_class(
        d,
        "SubP",
        &ty_params(&["x"]),
        vec![Type::Dict(p("P"), Rc::from([var("x")]))],
        vec![],
        vec![],
    );
    add_fd_class(d, "Q", &ty_params(&["x"]), vec![], vec![], vec![]);
    add_fd_class(
        d,
        "Collection",
        &ty_params(&["c", "a"]),
        vec![],
        vec![fd(&[0], &[1])],
        vec![],
    );
    add_fd_class(
        d,
        "SubColl",
        &ty_params(&["c", "a"]),
        vec![Type::Dict(p("Collection"), Rc::from([var("c"), var("a")]))],
        vec![fd(&[0], &[1])],
        vec![],
    );
    for name in ["Base", "Base2", "AB", "BC"] {
        add_fd_class(
            d,
            name,
            &ty_params(&["a", "s"]),
            vec![],
            vec![fd(&[0], &[1])],
            vec![],
        );
    }
    add_fd_class(
        d,
        "Pair",
        &ty_params(&["c", "a", "b"]),
        vec![],
        vec![fd(&[0], &[1, 2])],
        vec![],
    );
    add_fd_class(
        d,
        "Marked",
        &ty_params(&["a", "s", "tag"]),
        vec![],
        vec![fd(&[0], &[1])],
        vec![],
    );
    add_fd_class(
        d,
        "Chain",
        &ty_params(&["a", "b", "c"]),
        vec![],
        vec![fd(&[0], &[1]), fd(&[1], &[2])],
        vec![],
    );
    add_fd_class(
        d,
        "Indep",
        &ty_params(&["l", "r", "out"]),
        vec![],
        vec![fd(&[0], &[2]), fd(&[1], &[2])],
        vec![],
    );
}

fn add_fd_carrier_classes(d: &mut Decls) {
    add_fd_class(
        d,
        "HasP",
        &[("m", Kind::Type)],
        vec![quant_ty(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("P"), vec![var("x")])],
            Constraint::new(p("Collection"), vec![data("T", vec![var("x")]), ty("Int")]),
        )],
        vec![],
        vec![],
    );
    add_fd_class(
        d,
        "HasPAlpha",
        &[("m", Kind::Type)],
        vec![quant_ty(
            &[("y", Kind::Type)],
            vec![Constraint::new(p("P"), vec![var("y")])],
            Constraint::new(p("Collection"), vec![data("T", vec![var("y")]), ty("Int")]),
        )],
        vec![],
        vec![],
    );
    add_fd_class(
        d,
        "HasSubColl",
        &[("m", Kind::Type)],
        vec![quant_ty(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("SubP"), vec![var("x")])],
            Constraint::new(p("SubColl"), vec![data("T", vec![var("x")]), ty("Int")]),
        )],
        vec![],
        vec![],
    );
}

pub(super) fn fd_base_decls(
    p_user_present: bool,
    q_user_active: bool,
    global_col: Option<Type>,
) -> Decls {
    let mut d = base_decls();
    add_data(&mut d, "T", vec![Kind::Type]);
    add_data(&mut d, "User", vec![]);
    add_data(&mut d, "Admin", vec![]);
    add_data(&mut d, "LeftTag", vec![]);
    add_data(&mut d, "RightTag", vec![]);
    add_data(&mut d, "Mid", vec![]);
    add_data(&mut d, "Out", vec![]);
    add_data(&mut d, "List", vec![Kind::Type]);

    add_fd_base_classes(&mut d);
    add_fd_carrier_classes(&mut d);

    if p_user_present {
        add_instance(
            &mut d,
            "inst_p_user",
            &[],
            vec![],
            Constraint::new(p("P"), vec![data("User", vec![])]),
        );
    }
    add_instance(
        &mut d,
        "inst_p_admin",
        &[],
        vec![],
        Constraint::new(p("P"), vec![data("Admin", vec![])]),
    );
    if q_user_active {
        add_instance(
            &mut d,
            "inst_q_user",
            &[],
            vec![],
            Constraint::new(p("Q"), vec![data("User", vec![])]),
        );
    }
    if let Some(elem_ty) = global_col {
        add_instance(
            &mut d,
            "inst_col_t_user",
            &[],
            vec![],
            Constraint::new(
                p("Collection"),
                vec![data("T", vec![data("User", vec![])]), elem_ty],
            ),
        );
    }
    add_instance(
        &mut d,
        "inst_base_user",
        &[],
        vec![],
        Constraint::new(p("Base"), vec![data("User", vec![]), ty("String")]),
    );
    add_instance(
        &mut d,
        "inst_base2_user",
        &[],
        vec![],
        Constraint::new(p("Base2"), vec![data("User", vec![]), ty("Bool")]),
    );

    d.finish();
    d
}

#[test]
fn quant_vs_quant_competing_fd_rejects_consistently_regardless_of_order_or_premises() {
    let q_p = (
        Name::from("qp"),
        quant_c(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("P"), vec![var("x")])],
            Constraint::new(p("Collection"), vec![data("T", vec![var("x")]), ty("Int")]),
        ),
    );
    let q_q = (
        Name::from("qq"),
        quant_c(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("Q"), vec![var("x")])],
            Constraint::new(
                p("Collection"),
                vec![data("T", vec![var("x")]), ty("String")],
            ),
        ),
    );
    let meta_elem = Type::Var(Var::Meta(0));
    let t_user = data("T", vec![data("User", vec![])]);

    for (p_sat, q_sat) in [(true, true), (true, false), (false, false)] {
        let d = fd_base_decls(p_sat, q_sat, None);
        for target in [meta_elem.clone(), ty("Int"), ty("String")] {
            let query = ContextConstraint::Atomic(Constraint::new(
                p("Collection"),
                vec![t_user.clone(), target],
            ));
            let e_pq = entail_context_with_metas(&d, &[q_p.clone(), q_q.clone()], &query)
                .expect_err("expected Ambiguous for (P, Q)");
            let e_qp = entail_context_with_metas(&d, &[q_q.clone(), q_p.clone()], &query)
                .expect_err("expected Ambiguous for (Q, P)");
            assert!(
                matches!(e_pq, ElabError::Ambiguous(_, ref paths) if paths.len() == 2),
                "expected Ambiguous for (p_sat={p_sat}, q_sat={q_sat}): {e_pq:?}"
            );
            assert_eq!(e_pq, e_qp, "result must be independent of given order");
        }
    }
}

#[test]
fn unique_diamond_subsumption_and_unsatisfied_premise_behave_cleanly() {
    let q_p = (
        Name::from("qp"),
        quant_c(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("P"), vec![var("x")])],
            Constraint::new(p("Collection"), vec![data("T", vec![var("x")]), ty("Int")]),
        ),
    );
    let q_q_int = (
        Name::from("qqi"),
        quant_c(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("Q"), vec![var("x")])],
            Constraint::new(p("Collection"), vec![data("T", vec![var("x")]), ty("Int")]),
        ),
    );
    let meta_elem = Type::Var(Var::Meta(0));
    let t_user = data("T", vec![data("User", vec![])]);
    let open_q = ContextConstraint::Atomic(Constraint::new(
        p("Collection"),
        vec![t_user.clone(), meta_elem.clone()],
    ));

    // Unique justified improvement infers Int.
    let d_sat = fd_base_decls(true, true, None);
    let (_, metas) =
        entail_context_with_metas(&d_sat, from_ref(&q_p), &open_q).expect("unique satisfied");
    assert_eq!(metas.resolve(&meta_elem), ty("Int"));

    // Unsatisfied unique premise fails with NoInstance (no committed meta).
    let d_unsat = fd_base_decls(false, false, None);
    let err = entail_context_with_metas(&d_unsat, from_ref(&q_p), &open_q);
    assert!(
        matches!(err, Err(ElabError::NoInstance(ref c)) if c.class == p("P")),
        "expected missing P User, got {err:?}"
    );

    // Alpha-equivalent diamond collapses and infers Int.
    let diamond = [
        (
            Name::from("d1"),
            ContextConstraint::Atomic(Constraint::new(p("HasP"), vec![ty("Unit")])),
        ),
        (
            Name::from("d2"),
            ContextConstraint::Atomic(Constraint::new(p("HasPAlpha"), vec![ty("Unit")])),
        ),
    ];
    let (_, metas) = entail_context_with_metas(&d_sat, &diamond, &open_q).expect("alpha diamond");
    assert_eq!(metas.resolve(&meta_elem), ty("Int"));

    // Direct-vs-derived subsumption collapses and infers Int.
    let subsumed = [
        q_p.clone(),
        (
            Name::from("dsub"),
            ContextConstraint::Atomic(Constraint::new(p("HasSubColl"), vec![ty("Unit")])),
        ),
    ];
    let (_, metas) =
        entail_context_with_metas(&d_sat, &subsumed, &open_q).expect("direct subsumes derived");
    assert_eq!(metas.resolve(&meta_elem), ty("Int"));

    // Agreeing distinct quantified rules still conflict in both orders.
    let e1 = entail_context_with_metas(&d_sat, &[q_p.clone(), q_q_int.clone()], &open_q)
        .expect_err("expected conflict (P, QInt)");
    let e2 = entail_context_with_metas(&d_sat, &[q_q_int, q_p], &open_q)
        .expect_err("expected conflict (QInt, P)");
    assert!(matches!(e1, ElabError::Ambiguous(..)));
    assert_eq!(e1, e2);
}

#[test]
fn quant_vs_global_and_unknown_deferral_and_atomic_conflict() {
    let q_p = (
        Name::from("qp"),
        quant_c(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("P"), vec![var("x")])],
            Constraint::new(p("Collection"), vec![data("T", vec![var("x")]), ty("Int")]),
        ),
    );
    let meta_elem = Type::Var(Var::Meta(0));
    let meta_u = Type::Var(Var::Meta(1));
    let t_user = data("T", vec![data("User", vec![])]);

    // Quant(Int) vs global(String), both P-sat and P-unsat.
    for p_sat in [true, false] {
        let d = fd_base_decls(p_sat, false, Some(ty("String")));
        for target in [meta_elem.clone(), ty("Int"), ty("String")] {
            let query = ContextConstraint::Atomic(Constraint::new(
                p("Collection"),
                vec![t_user.clone(), target],
            ));
            assert!(
                matches!(
                    entail_context_with_metas(&d, from_ref(&q_p), &query),
                    Err(ElabError::Ambiguous(..))
                ),
                "quant vs global must reject (p_sat={p_sat})"
            );
        }

        // Unknown determining arg T ?u must defer rather than commit Int early.
        let unknown_q = ContextConstraint::Atomic(Constraint::new(
            p("Collection"),
            vec![data("T", vec![meta_u.clone()]), meta_elem.clone()],
        ));
        assert!(matches!(
            entail_context_with_metas(&d, from_ref(&q_p), &unknown_q),
            Err(ElabError::Stuck(_))
        ));
        // Even explicit Int with T ?u must defer while global Collection (T User) String is Unknown.
        let unknown_explicit = ContextConstraint::Atomic(Constraint::new(
            p("Collection"),
            vec![data("T", vec![meta_u.clone()]), ty("Int")],
        ));
        assert!(matches!(
            entail_context_with_metas(&d, from_ref(&q_p), &unknown_explicit),
            Err(ElabError::Stuck(_))
        ));
        // Disjoint refinement T Admin resolves cleanly to Int.
        let admin_q = ContextConstraint::Atomic(Constraint::new(
            p("Collection"),
            vec![data("T", vec![data("Admin", vec![])]), meta_elem.clone()],
        ));
        let (_, metas) =
            entail_context_with_metas(&d, from_ref(&q_p), &admin_q).expect("disjoint Admin");
        assert_eq!(metas.resolve(&meta_elem), ty("Int"));
    }

    // Atomic-vs-atomic competing givens conflict in both orders.
    let d_none = fd_base_decls(false, false, None);
    let a_int = (
        Name::from("ai"),
        ContextConstraint::Atomic(Constraint::new(
            p("Collection"),
            vec![t_user.clone(), ty("Int")],
        )),
    );
    let a_str = (
        Name::from("as"),
        ContextConstraint::Atomic(Constraint::new(
            p("Collection"),
            vec![t_user.clone(), ty("String")],
        )),
    );
    let open_q = ContextConstraint::Atomic(Constraint::new(
        p("Collection"),
        vec![t_user.clone(), meta_elem.clone()],
    ));
    let e1 = entail_context_with_metas(&d_none, &[a_int.clone(), a_str.clone()], &open_q)
        .expect_err("expected atomic conflict (Int, String)");
    let e2 = entail_context_with_metas(&d_none, &[a_str, a_int], &open_q)
        .expect_err("expected atomic conflict (String, Int)");
    assert!(matches!(e1, ElabError::Ambiguous(..)));
    assert_eq!(e1, e2);

    // Unknown atomic given defers quantified improvement until resolved.
    let d_sat = fd_base_decls(true, false, None);
    let a_unknown = (
        Name::from("au"),
        ContextConstraint::Atomic(Constraint::new(
            p("Collection"),
            vec![data("T", vec![meta_u]), ty("String")],
        )),
    );
    assert!(matches!(
        entail_context_with_metas(&d_sat, &[q_p, a_unknown], &open_q),
        Err(ElabError::Stuck(_))
    ));
}
