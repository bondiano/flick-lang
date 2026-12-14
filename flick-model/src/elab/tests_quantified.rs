use std::rc::Rc;

use super::tests::{add_instance, base_decls, dict, p, var};
use super::*;
use crate::check::Checker;
use crate::decls::Class;
use crate::types::{Kind, Scheme, Stage, Type};

fn quant_monad_super(binder: &str, premise_cls: &str, k_f: &Kind) -> Type {
    Type::Forall(Rc::new(Scheme::new(
        vec![(Name::from(binder), k_f.clone())],
        Type::fun(
            dict(premise_cls, vec![var(binder)]),
            Stage::Pure,
            dict("Monad", vec![Type::app(var("t"), var(binder))]),
        ),
    )))
}

pub(super) fn add_unary_class(
    d: &mut Decls,
    name: &str,
    param: &str,
    kind: Kind,
    supers: Vec<Type>,
) {
    d.params.insert(p(name), vec![kind]);
    d.classes.insert(
        p(name),
        Class {
            params: vec![Name::from(param)],
            supers,
            fundeps: vec![],
            methods: vec![],
        },
    );
}

pub(super) fn monad_trans_decls() -> Decls {
    let mut d = base_decls();
    let k_f = Kind::Arrow(Rc::new(Kind::Type), Rc::new(Kind::Type));
    let k_t = Kind::Arrow(Rc::new(k_f.clone()), Rc::new(k_f.clone()));
    let k_g = Kind::Arrow(Rc::new(k_t.clone()), Rc::new(k_t.clone()));

    add_unary_class(
        &mut d,
        "Applicative",
        "f",
        k_f.clone(),
        vec![dict("Functor", vec![var("f")])],
    );
    add_unary_class(
        &mut d,
        "Monad",
        "m",
        k_f.clone(),
        vec![dict("Applicative", vec![var("m")])],
    );

    let quant_m = quant_monad_super("m", "Monad", &k_f);
    let quant_n = quant_monad_super("n", "Monad", &k_f);
    let alt_quant = quant_monad_super("n", "Applicative", &k_f);
    add_unary_class(
        &mut d,
        "MonadTrans",
        "t",
        k_t.clone(),
        vec![quant_m.clone()],
    );
    add_unary_class(&mut d, "LeftTrans", "t", k_t.clone(), vec![quant_m]);
    add_unary_class(&mut d, "RightTrans", "t", k_t.clone(), vec![quant_n]);
    add_unary_class(
        &mut d,
        "BothTrans",
        "t",
        k_t.clone(),
        vec![
            dict("LeftTrans", vec![var("t")]),
            dict("RightTrans", vec![var("t")]),
        ],
    );
    add_unary_class(
        &mut d,
        "BothTransRev",
        "t",
        k_t.clone(),
        vec![
            dict("RightTrans", vec![var("t")]),
            dict("LeftTrans", vec![var("t")]),
        ],
    );
    let quant_meta = Type::Forall(Rc::new(Scheme::new(
        vec![(Name::from("u"), k_t.clone())],
        Type::fun(
            dict("MonadTrans", vec![var("u")]),
            Stage::Pure,
            dict("MonadTrans", vec![Type::app(var("g"), var("u"))]),
        ),
    )));
    add_unary_class(&mut d, "MetaTrans", "g", k_g, vec![quant_meta]);
    add_unary_class(&mut d, "AltTrans", "t", k_t.clone(), vec![alt_quant]);
    add_unary_class(
        &mut d,
        "BadBothLR",
        "t",
        k_t.clone(),
        vec![
            dict("LeftTrans", vec![var("t")]),
            dict("AltTrans", vec![var("t")]),
        ],
    );
    add_unary_class(
        &mut d,
        "BadBothRL",
        "t",
        k_t,
        vec![
            dict("AltTrans", vec![var("t")]),
            dict("LeftTrans", vec![var("t")]),
        ],
    );
    d.finish();
    d
}

#[test]
fn quantified_superclasses_elaborate_transitively_and_pass_core_checker() {
    let d = monad_trans_decls();
    assert_eq!(
        check_quant_coherence(&d),
        Ok(()),
        "coherent transformer hierarchy must pass check_quant_coherence"
    );

    let k_f = Kind::Arrow(Rc::new(Kind::Type), Rc::new(Kind::Type));
    let k_t = Kind::Arrow(Rc::new(k_f.clone()), Rc::new(k_f.clone()));

    let givens = vec![
        (
            Name::from("d_t"),
            Constraint::new(p("MonadTrans"), vec![var("t")]),
        ),
        (
            Name::from("d_u"),
            Constraint::new(p("MonadTrans"), vec![var("u")]),
        ),
        (
            Name::from("d_m"),
            Constraint::new(p("Monad"), vec![var("m")]),
        ),
    ];
    let tu_m = Type::app(var("t"), Type::app(var("u"), var("m")));

    for label in ["Monad", "Applicative", "Functor"] {
        let term = entail(&d, &givens, &Constraint::new(p(label), vec![tu_m.clone()]))
            .unwrap_or_else(|err| panic!("{label} (t (u m)) must resolve transitively: {err:?}"));
        let wrapped = Term::lam("d_t", Term::lam("d_u", Term::lam("d_m", term)));
        let scheme = Scheme::new(
            vec![
                (Name::from("t"), k_t.clone()),
                (Name::from("u"), k_t.clone()),
                (Name::from("m"), k_f.clone()),
            ],
            Type::fun(
                dict("MonadTrans", vec![var("t")]),
                Stage::Pure,
                Type::fun(
                    dict("MonadTrans", vec![var("u")]),
                    Stage::Pure,
                    Type::fun(
                        dict("Monad", vec![var("m")]),
                        Stage::Pure,
                        dict(label, vec![tu_m.clone()]),
                    ),
                ),
            ),
        );
        Checker::new(&d)
            .check_top(&wrapped, &scheme)
            .unwrap_or_else(|err| panic!("elaborated {label} dictionary must type-check: {err}"));
    }
}

#[test]
fn positive_diamond_distinct_binders_collapses_in_both_orders_and_typechecks() {
    let d = monad_trans_decls();
    let k_f = Kind::Arrow(Rc::new(Kind::Type), Rc::new(Kind::Type));
    let k_t = Kind::Arrow(Rc::new(k_f.clone()), Rc::new(k_f.clone()));
    let tm = Type::app(var("t"), var("m"));

    let mut diamond_terms = Vec::new();
    for both_cls in ["BothTrans", "BothTransRev"] {
        let givens = vec![
            (
                Name::from("d_both"),
                Constraint::new(p(both_cls), vec![var("t")]),
            ),
            (
                Name::from("d_m"),
                Constraint::new(p("Monad"), vec![var("m")]),
            ),
        ];
        for target_cls in ["Monad", "Applicative", "Functor"] {
            let term = entail(
                &d,
                &givens,
                &Constraint::new(p(target_cls), vec![tm.clone()]),
            )
            .unwrap_or_else(|e| {
                panic!("α-equivalent diamond {both_cls} must resolve {target_cls}: {e:?}")
            });
            if target_cls == "Monad" {
                diamond_terms.push(term.clone());
            }
            let wrapped = Term::lam("d_both", Term::lam("d_m", term));
            let scheme = Scheme::new(
                vec![
                    (Name::from("t"), k_t.clone()),
                    (Name::from("m"), k_f.clone()),
                ],
                Type::fun(
                    dict(both_cls, vec![var("t")]),
                    Stage::Pure,
                    Type::fun(
                        dict("Monad", vec![var("m")]),
                        Stage::Pure,
                        dict(target_cls, vec![tm.clone()]),
                    ),
                ),
            );
            Checker::new(&d)
                .check_top(&wrapped, &scheme)
                .unwrap_or_else(|err| {
                    panic!("diamond {both_cls} -> {target_cls} dictionary must type-check: {err}")
                });
        }
    }
    // Mirrors Lean `open_diamond_normal_forms_distinct`: the two open diamond paths
    // select distinct superclass slots (`$LeftTrans` vs `$RightTrans`) before closing.
    assert_ne!(
        format!("{:?}", diamond_terms[0]),
        format!("{:?}", diamond_terms[1]),
        "open left/right diamond terms project different slots before closing"
    );

    // Direct pair of α-equivalent quantified givens in both given orders.
    for (first, second) in [("LeftTrans", "RightTrans"), ("RightTrans", "LeftTrans")] {
        let givens = vec![
            (Name::from("d_1"), Constraint::new(p(first), vec![var("t")])),
            (
                Name::from("d_2"),
                Constraint::new(p(second), vec![var("t")]),
            ),
            (
                Name::from("d_m"),
                Constraint::new(p("Monad"), vec![var("m")]),
            ),
        ];
        assert!(
            entail(&d, &givens, &Constraint::new(p("Monad"), vec![tm.clone()])).is_ok(),
            "α-equivalent {first}/{second} givens must collapse"
        );
    }
}

#[test]
fn quantified_superclasses_enforce_strict_overlap_coherence() {
    let d = monad_trans_decls();
    let k_f = Kind::Arrow(Rc::new(Kind::Type), Rc::new(Kind::Type));
    let diamond_q = Constraint::new(p("Monad"), vec![Type::app(var("t"), var("m"))]);

    // Distinct quantified givens in BOTH orders must be rejected as Ambiguous.
    for (first, second) in [("MonadTrans", "AltTrans"), ("AltTrans", "MonadTrans")] {
        let conflict_givens = vec![
            (Name::from("d_1"), Constraint::new(p(first), vec![var("t")])),
            (
                Name::from("d_2"),
                Constraint::new(p(second), vec![var("t")]),
            ),
            (
                Name::from("d_m"),
                Constraint::new(p("Monad"), vec![var("m")]),
            ),
        ];
        let err = entail(&d, &conflict_givens, &diamond_q)
            .expect_err("distinct quantified givens matching same head must conflict");
        assert!(matches!(err, ElabError::Ambiguous(_, ref cs) if cs.len() == 2));
    }

    // Negative diamond through a single subclass (`BadBothLR` and `BadBothRL`) must fail.
    for bad_cls in ["BadBothLR", "BadBothRL"] {
        let bad_givens = vec![
            (
                Name::from("d_bad"),
                Constraint::new(p(bad_cls), vec![var("t")]),
            ),
            (
                Name::from("d_m"),
                Constraint::new(p("Monad"), vec![var("m")]),
            ),
        ];
        let err = entail(&d, &bad_givens, &diamond_q)
            .expect_err("negative diamond with distinct premises must be rejected");
        assert!(
            matches!(err, ElabError::Ambiguous(_, ref cs) if cs.len() == 2),
            "{bad_cls}: expected Ambiguous(2), got {err:?}"
        );
    }

    // Quantified given overlapping a global instance must fail in BOTH given orders.
    let mut d_global = monad_trans_decls();
    d_global.params.insert(p("MyT"), vec![k_f.clone()]);
    add_instance(
        &mut d_global,
        "inst_monad_myt",
        &[("m", k_f)],
        vec![Constraint::new(p("Monad"), vec![var("m")])],
        Constraint::new(p("Monad"), vec![Type::app(Type::con("M", "MyT"), var("m"))]),
    );
    d_global.finish();
    let overlap_q = Constraint::new(p("Monad"), vec![Type::app(Type::con("M", "MyT"), var("m"))]);
    let g_mt = (
        Name::from("d_mt"),
        Constraint::new(p("MonadTrans"), vec![Type::con("M", "MyT")]),
    );
    let g_m = (
        Name::from("d_m"),
        Constraint::new(p("Monad"), vec![var("m")]),
    );
    for overlap_givens in [vec![g_mt.clone(), g_m.clone()], vec![g_m, g_mt]] {
        let err = entail(&d_global, &overlap_givens, &overlap_q)
            .expect_err("quantified given overlapping global instance must conflict");
        assert!(matches!(err, ElabError::Ambiguous(_, ref cs) if cs.len() == 2));
    }
}

#[test]
fn quant_to_quant_transitive_typechecks() {
    let d = monad_trans_decls();
    let k_f = Kind::Arrow(Rc::new(Kind::Type), Rc::new(Kind::Type));
    let k_t = Kind::Arrow(Rc::new(k_f.clone()), Rc::new(k_f.clone()));
    let k_g = Kind::Arrow(Rc::new(k_t.clone()), Rc::new(k_t.clone()));

    let meta_givens = vec![
        (
            Name::from("d_g"),
            Constraint::new(p("MetaTrans"), vec![var("g")]),
        ),
        (
            Name::from("d_u"),
            Constraint::new(p("MonadTrans"), vec![var("u")]),
        ),
        (
            Name::from("d_m"),
            Constraint::new(p("Monad"), vec![var("m")]),
        ),
    ];
    let gum = Type::app(Type::app(var("g"), var("u")), var("m"));
    for target_cls in ["Monad", "Applicative", "Functor"] {
        let term = entail(
            &d,
            &meta_givens,
            &Constraint::new(p(target_cls), vec![gum.clone()]),
        )
        .unwrap_or_else(|e| panic!("MetaTrans must resolve {target_cls} (g u m): {e:?}"));
        let wrapped = Term::lam("d_g", Term::lam("d_u", Term::lam("d_m", term)));
        let scheme = Scheme::new(
            vec![
                (Name::from("g"), k_g.clone()),
                (Name::from("u"), k_t.clone()),
                (Name::from("m"), k_f.clone()),
            ],
            Type::fun(
                dict("MetaTrans", vec![var("g")]),
                Stage::Pure,
                Type::fun(
                    dict("MonadTrans", vec![var("u")]),
                    Stage::Pure,
                    Type::fun(
                        dict("Monad", vec![var("m")]),
                        Stage::Pure,
                        dict(target_cls, vec![gum.clone()]),
                    ),
                ),
            ),
        );
        Checker::new(&d)
            .check_top(&wrapped, &scheme)
            .unwrap_or_else(|err| panic!("MetaTrans -> {target_cls} must type-check: {err}"));
    }
}

fn add_unary_inst(d: &mut Decls, name: &str, cls: &str, con: &str) {
    add_instance(
        d,
        name,
        &[("a", Kind::Type)],
        vec![Constraint::new(p(cls), vec![var("a")])],
        Constraint::new(p(cls), vec![Type::app(Type::con("M", con), var("a"))]),
    );
}

fn rose_tree_decls() -> (Decls, Kind, QuantConstraint, QuantConstraint) {
    let mut d = base_decls();
    let k_f = Kind::Arrow(Rc::new(Kind::Type), Rc::new(Kind::Type));
    for (name, supers) in [("Eq", vec![]), ("Ord", vec![dict("Eq", vec![var("a")])])] {
        d.params.insert(p(name), vec![Kind::Type]);
        d.classes.insert(
            p(name),
            Class {
                params: vec![Name::from("a")],
                supers,
                fundeps: vec![],
                methods: vec![],
            },
        );
    }
    d.params.insert(p("Option"), vec![Kind::Type]);
    d.params.insert(p("List"), vec![Kind::Type]);
    d.params.insert(p("Tree"), vec![k_f.clone(), Kind::Type]);

    let int = Type::con("Prelude", "Int");
    add_instance(
        &mut d,
        "inst_eq_int",
        &[],
        vec![],
        Constraint::new(p("Eq"), vec![int.clone()]),
    );
    add_instance(
        &mut d,
        "inst_ord_int",
        &[],
        vec![],
        Constraint::new(p("Ord"), vec![int]),
    );
    add_unary_inst(&mut d, "inst_eq_option", "Eq", "Option");
    add_unary_inst(&mut d, "inst_eq_list", "Eq", "List");
    add_unary_inst(&mut d, "inst_ord_list", "Ord", "List");

    let quant_eq_f = QuantConstraint::new(
        vec![(Name::from("b"), Kind::Type)],
        vec![Constraint::new(p("Eq"), vec![var("b")])],
        Constraint::new(p("Eq"), vec![Type::app(var("f"), var("b"))]),
    );
    let quant_ord_f = QuantConstraint::new(
        vec![(Name::from("b"), Kind::Type)],
        vec![Constraint::new(p("Ord"), vec![var("b")])],
        Constraint::new(p("Ord"), vec![Type::app(var("f"), var("b"))]),
    );
    let tree_fa = Type::app(Type::app(Type::con("M", "Tree"), var("f")), var("a"));
    let vars_fa = vec![
        (Name::from("f"), k_f.clone()),
        (Name::from("a"), Kind::Type),
    ];
    d.instances.insert(
        p("inst_eq_tree"),
        Scheme::new(
            vars_fa.clone(),
            Type::fun(
                dict("Eq", vec![var("a")]),
                Stage::Pure,
                Type::fun(
                    quant_eq_f.to_dict_type(),
                    Stage::Pure,
                    dict("Eq", vec![tree_fa.clone()]),
                ),
            ),
        ),
    );
    d.instances.insert(
        p("inst_ord_tree"),
        Scheme::new(
            vars_fa,
            Type::fun(
                dict("Ord", vec![var("a")]),
                Stage::Pure,
                Type::fun(
                    quant_eq_f.to_dict_type(),
                    Stage::Pure,
                    Type::fun(
                        quant_ord_f.to_dict_type(),
                        Stage::Pure,
                        dict("Ord", vec![tree_fa]),
                    ),
                ),
            ),
        ),
    );
    d.finish();
    (d, k_f, quant_eq_f, quant_ord_f)
}

#[test]
fn quantified_container_constraints_rose_tree_and_subsumption_pass_core_checker() {
    let (d, k_f, quant_eq_f, quant_ord_f) = rose_tree_decls();

    // 1. Elaborate Eq (Tree List (Option Int)) — requires discharging quantified Eq (List b)
    let opt_int = Type::app(Type::con("M", "Option"), Type::con("Prelude", "Int"));
    let tree_list_opt_int = Type::app(
        Type::app(Type::con("M", "Tree"), Type::con("M", "List")),
        opt_int.clone(),
    );
    let eq_tree_term = entail_context(
        &d,
        &[],
        &ContextConstraint::Atomic(Constraint::new(p("Eq"), vec![tree_list_opt_int.clone()])),
    )
    .expect("Eq (Tree List (Option Int)) must elaborate via quantified constraint discharge");
    Checker::new(&d)
        .check_top(
            &eq_tree_term,
            &Scheme::new(vec![], dict("Eq", vec![tree_list_opt_int])),
        )
        .expect("elaborated Eq (Tree List (Option Int)) must pass core checker");

    // 2. Elaborate Ord (Tree List Int) — discharges both quantified Eq and Ord for List
    let tree_list_int = Type::app(
        Type::app(Type::con("M", "Tree"), Type::con("M", "List")),
        Type::con("Prelude", "Int"),
    );
    let ord_tree_term = entail_context(
        &d,
        &[],
        &ContextConstraint::Atomic(Constraint::new(p("Ord"), vec![tree_list_int.clone()])),
    )
    .expect("Ord (Tree List Int) must elaborate");
    Checker::new(&d)
        .check_top(
            &ord_tree_term,
            &Scheme::new(vec![], dict("Ord", vec![tree_list_int])),
        )
        .expect("elaborated Ord (Tree List Int) must pass core checker");

    // 3. Direct quantified Eq + Ord givens together: Eq (f (Option Int)) subsumes derived Ord->$Eq
    let direct_givens = vec![
        (
            Name::from("d_eq_f"),
            ContextConstraint::Quant(quant_eq_f.clone()),
        ),
        (
            Name::from("d_ord_f"),
            ContextConstraint::Quant(quant_ord_f.clone()),
        ),
    ];
    let f_opt_int = Type::app(var("f"), opt_int);
    let direct_eq = entail_context(
        &d,
        &direct_givens,
        &ContextConstraint::Atomic(Constraint::new(p("Eq"), vec![f_opt_int.clone()])),
    )
    .expect("direct forall Eq subsumes derived Ord->$Eq without conflict");
    let wrapped = Term::lam("d_eq_f", Term::lam("d_ord_f", direct_eq));
    let scheme = Scheme::new(
        vec![(Name::from("f"), k_f)],
        Type::fun(
            quant_eq_f.to_dict_type(),
            Stage::Pure,
            Type::fun(
                quant_ord_f.to_dict_type(),
                Stage::Pure,
                dict("Eq", vec![f_opt_int]),
            ),
        ),
    );
    Checker::new(&d)
        .check_top(&wrapped, &scheme)
        .expect("direct quantified Eq elimination must pass core checker");
}
