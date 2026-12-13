use std::rc::Rc;
use std::slice::from_ref;

use super::tests::{add_instance, base_decls, data, fn_pure, fn_rt, p, ty, var};
use super::tests_quantified_fd::{add_data, add_fd_class, fd_base_decls, quant_c};
use super::*;
use crate::decls::{Class, Fundep};
use crate::types::{Kind, Scheme, Stage, Type, Var};

#[test]
fn equality_only_fd_does_not_fire_on_strict_subtyping_variance() {
    let mut d = base_decls();
    add_data(&mut d, "User", vec![]);
    // Covariant container `Box a` (from base_decls) + MapOut (-, +) with a -> b.
    d.params.insert(p("MapOut"), vec![Kind::Type, Kind::Type]);
    d.classes.insert(
        p("MapOut"),
        Class {
            params: vec![Name::from("a"), Name::from("b")],
            supers: vec![],
            fundeps: vec![Fundep {
                from: vec![0],
                to: vec![1],
            }],
            methods: vec![Name::from("map_out")],
        },
    );
    d.values.insert(
        p("map_out"),
        Scheme::new(
            vec![(Name::from("a"), Kind::Type), (Name::from("b"), Kind::Type)],
            Type::fun(
                Type::Dict(p("MapOut"), Rc::from([var("a"), var("b")])),
                Stage::Pure,
                Type::fun(var("a"), Stage::Pure, var("b")),
            ),
        ),
    );
    add_fd_class(&mut d, "P", &[("x", Kind::Type)], vec![], vec![], vec![]);
    add_instance(
        &mut d,
        "inst_p_user",
        &[],
        vec![],
        Constraint::new(p("P"), vec![data("User", vec![])]),
    );
    d.finish();

    let q_async = (
        Name::from("qa"),
        quant_c(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("P"), vec![var("x")])],
            Constraint::new(
                p("MapOut"),
                vec![
                    Type::Tuple(Rc::from([var("x"), data("Box", vec![fn_rt("Async")])])),
                    ty("Int"),
                ],
            ),
        ),
    );
    let meta_b = Type::Var(Var::Meta(0));

    // Strict subtype (Unit -> Unit <= Unit ->{Async} Unit) must NOT trigger FD improvement.
    let sub_open = ContextConstraint::Atomic(Constraint::new(
        p("MapOut"),
        vec![
            Type::Tuple(Rc::from([
                data("User", vec![]),
                data("Box", vec![fn_pure()]),
            ])),
            meta_b.clone(),
        ],
    ));
    assert!(matches!(
        entail_context_with_metas(&d, from_ref(&q_async), &sub_open),
        Err(ElabError::Stuck(_))
    ));

    // Exact match improves ?b := Int and solves.
    let exact_open = ContextConstraint::Atomic(Constraint::new(
        p("MapOut"),
        vec![
            Type::Tuple(Rc::from([
                data("User", vec![]),
                data("Box", vec![fn_rt("Async")]),
            ])),
            meta_b.clone(),
        ],
    ));
    let (_, metas) =
        entail_context_with_metas(&d, from_ref(&q_async), &exact_open).expect("exact improves");
    assert_eq!(metas.resolve(&meta_b), ty("Int"));

    // Known target Int still resolves via contravariant variance match.
    let sub_known = ContextConstraint::Atomic(Constraint::new(
        p("MapOut"),
        vec![
            Type::Tuple(Rc::from([
                data("User", vec![]),
                data("Box", vec![fn_pure()]),
            ])),
            ty("Int"),
        ],
    ));
    assert!(entail_context_with_metas(&d, &[q_async], &sub_known).is_ok());
}

#[test]
fn fd_only_premise_vars_infer_and_reject_conflicts() {
    let d = fd_base_decls(true, true, None);
    let t_user = data("T", vec![data("User", vec![])]);
    let meta_a = Type::Var(Var::Meta(0));

    let q_fd_list = (
        Name::from("qfl"),
        quant_c(
            &[("a", Kind::Type), ("s", Kind::Type)],
            vec![Constraint::new(p("Base"), vec![var("a"), var("s")])],
            Constraint::new(
                p("Collection"),
                vec![data("T", vec![var("a")]), data("List", vec![var("s")])],
            ),
        ),
    );
    let q_fd_list2 = (
        Name::from("qfl2"),
        quant_c(
            &[("a", Kind::Type), ("s", Kind::Type)],
            vec![Constraint::new(p("Base2"), vec![var("a"), var("s")])],
            Constraint::new(
                p("Collection"),
                vec![data("T", vec![var("a")]), data("List", vec![var("s")])],
            ),
        ),
    );
    let q_str = (
        Name::from("qs"),
        quant_c(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("Q"), vec![var("x")])],
            Constraint::new(
                p("Collection"),
                vec![data("T", vec![var("x")]), ty("String")],
            ),
        ),
    );
    let open_col = ContextConstraint::Atomic(Constraint::new(
        p("Collection"),
        vec![t_user, meta_a.clone()],
    ));
    let (_, metas) =
        entail_context_with_metas(&d, from_ref(&q_fd_list), &open_col).expect("unique fd list");
    assert_eq!(metas.resolve(&meta_a), data("List", vec![ty("String")]));

    for (left, right) in [(q_fd_list.clone(), q_str), (q_fd_list, q_fd_list2)] {
        let e1 = entail_context_with_metas(&d, &[left.clone(), right.clone()], &open_col)
            .expect_err("expected FD-only conflict (L, R)");
        let e2 = entail_context_with_metas(&d, &[right, left], &open_col)
            .expect_err("expected FD-only conflict (R, L)");
        assert!(matches!(e1, ElabError::Ambiguous(..)));
        assert_eq!(e1, e2);
    }
}

#[test]
fn multi_param_marked_agrees_or_conflicts_order_independently() {
    let d = fd_base_decls(true, true, None);
    let t_user = data("T", vec![data("User", vec![])]);
    let meta_a = Type::Var(Var::Meta(0));

    let m_left_int = (
        Name::from("ml"),
        quant_c(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("P"), vec![var("x")])],
            Constraint::new(
                p("Marked"),
                vec![
                    data("T", vec![var("x")]),
                    ty("Int"),
                    data("LeftTag", vec![]),
                ],
            ),
        ),
    );
    let m_right_int = (
        Name::from("mri"),
        quant_c(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("Q"), vec![var("x")])],
            Constraint::new(
                p("Marked"),
                vec![
                    data("T", vec![var("x")]),
                    ty("Int"),
                    data("RightTag", vec![]),
                ],
            ),
        ),
    );
    let m_right_str = (
        Name::from("mrs"),
        quant_c(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("Q"), vec![var("x")])],
            Constraint::new(
                p("Marked"),
                vec![
                    data("T", vec![var("x")]),
                    ty("String"),
                    data("RightTag", vec![]),
                ],
            ),
        ),
    );
    let marked_q = ContextConstraint::Atomic(Constraint::new(
        p("Marked"),
        vec![t_user, meta_a.clone(), data("LeftTag", vec![])],
    ));
    let (_, metas) = entail_context_with_metas(&d, &[m_left_int.clone(), m_right_int], &marked_q)
        .expect("agreeing tags");
    assert_eq!(metas.resolve(&meta_a), ty("Int"));
    let e1 = entail_context_with_metas(&d, &[m_left_int.clone(), m_right_str.clone()], &marked_q)
        .expect_err("expected Marked conflict (L, R)");
    let e2 = entail_context_with_metas(&d, &[m_right_str, m_left_int], &marked_q)
        .expect_err("expected Marked conflict (R, L)");
    assert!(matches!(e1, ElabError::Ambiguous(..)));
    assert_eq!(e1, e2);
}

#[test]
fn multi_fd_chains_resolve_cleanly() {
    let d = fd_base_decls(true, true, None);
    let t_user = data("T", vec![data("User", vec![])]);
    let meta_a = Type::Var(Var::Meta(0));
    let meta_b = Type::Var(Var::Meta(1));

    // Multi-FD chain across classes AB + BC.
    let q_ab = (
        Name::from("qab"),
        quant_c(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("P"), vec![var("x")])],
            Constraint::new(
                p("AB"),
                vec![data("T", vec![var("x")]), data("Mid", vec![])],
            ),
        ),
    );
    let q_bc_direct = (
        Name::from("qbcd"),
        ContextConstraint::Atomic(Constraint::new(
            p("BC"),
            vec![data("Mid", vec![]), data("Out", vec![])],
        )),
    );
    let (_, metas) = entail_all_with_metas(
        &d,
        &[q_ab, q_bc_direct],
        &[
            Constraint::new(p("BC"), vec![meta_a.clone(), meta_b.clone()]),
            Constraint::new(p("AB"), vec![t_user.clone(), meta_a.clone()]),
        ],
    )
    .expect("two-class FD chain");
    assert_eq!(metas.resolve(&meta_a), data("Mid", vec![]));
    assert_eq!(metas.resolve(&meta_b), data("Out", vec![]));

    // Same-class chained FDs Chain a b c | a -> b, b -> c.
    let q_chain = (
        Name::from("qch"),
        quant_c(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("P"), vec![var("x")])],
            Constraint::new(
                p("Chain"),
                vec![data("T", vec![var("x")]), ty("Int"), ty("String")],
            ),
        ),
    );
    let (_, metas) = entail_context_with_metas(
        &d,
        &[q_chain],
        &ContextConstraint::Atomic(Constraint::new(
            p("Chain"),
            vec![t_user, meta_a.clone(), meta_b.clone()],
        )),
    )
    .expect("same-class FD chain");
    assert_eq!(metas.resolve(&meta_a), ty("Int"));
    assert_eq!(metas.resolve(&meta_b), ty("String"));
}

#[test]
fn cross_fd_conflict_and_multi_column_rollback() {
    let d = fd_base_decls(true, true, None);
    let t_user = data("T", vec![data("User", vec![])]);
    let meta_a = Type::Var(Var::Meta(0));

    // Cross-FD conflict on Indep l r out | l -> out, r -> out.
    let q_indep_l = (
        Name::from("qil"),
        quant_c(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("P"), vec![var("x")])],
            Constraint::new(
                p("Indep"),
                vec![
                    data("T", vec![var("x")]),
                    data("LeftTag", vec![]),
                    ty("Int"),
                ],
            ),
        ),
    );
    let q_indep_r = (
        Name::from("qir"),
        quant_c(
            &[("y", Kind::Type)],
            vec![Constraint::new(p("Q"), vec![var("y")])],
            Constraint::new(
                p("Indep"),
                vec![
                    data("RightTag", vec![]),
                    data("T", vec![var("y")]),
                    ty("String"),
                ],
            ),
        ),
    );
    let indep_q = ContextConstraint::Atomic(Constraint::new(
        p("Indep"),
        vec![t_user.clone(), t_user.clone(), meta_a.clone()],
    ));
    let e1 = entail_context_with_metas(&d, &[q_indep_l.clone(), q_indep_r.clone()], &indep_q)
        .expect_err("expected Indep cross-FD conflict (L, R)");
    let e2 = entail_context_with_metas(&d, &[q_indep_r, q_indep_l], &indep_q)
        .expect_err("expected Indep cross-FD conflict (R, L)");
    assert!(matches!(e1, ElabError::Ambiguous(..)));
    assert_eq!(e1, e2);

    // Failed multi-column FD trial leaves no mutations.
    let q_pair = (
        Name::from("qpair"),
        quant_c(
            &[("x", Kind::Type)],
            vec![Constraint::new(p("P"), vec![var("x")])],
            Constraint::new(
                p("Pair"),
                vec![data("T", vec![var("x")]), ty("Int"), ty("String")],
            ),
        ),
    );
    let pair_fail =
        ContextConstraint::Atomic(Constraint::new(p("Pair"), vec![t_user, meta_a, ty("Bool")]));
    assert!(matches!(
        entail_context_with_metas(&d, &[q_pair], &pair_fail),
        Err(ElabError::NoInstance(_))
    ));
}
