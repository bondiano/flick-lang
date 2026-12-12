use std::rc::Rc;

use super::tests::{add_instance, base_decls, dict, p, var};
use super::*;
use crate::check::Checker;
use crate::decls::Class;
use crate::types::{Kind, Scheme, Stage, Type};

fn monad_trans_decls() -> Decls {
    let mut d = base_decls();
    let k_f = Kind::Arrow(Rc::new(Kind::Type), Rc::new(Kind::Type));
    let k_t = Kind::Arrow(Rc::new(k_f.clone()), Rc::new(k_f.clone()));

    // Applicative f (superclass: Functor f)
    d.params.insert(p("Applicative"), vec![k_f.clone()]);
    d.classes.insert(
        p("Applicative"),
        Class {
            params: vec![Name::from("f")],
            supers: vec![dict("Functor", vec![var("f")])],
            methods: vec![],
        },
    );
    // Monad m (superclass: Applicative m)
    d.params.insert(p("Monad"), vec![k_f.clone()]);
    d.classes.insert(
        p("Monad"),
        Class {
            params: vec![Name::from("m")],
            supers: vec![dict("Applicative", vec![var("m")])],
            methods: vec![],
        },
    );
    // MonadTrans t (quantified superclass: forall m. Monad m => Monad (t m))
    let quant_monad = Type::Forall(Rc::new(Scheme::new(
        vec![(Name::from("m"), k_f.clone())],
        Type::fun(
            dict("Monad", vec![var("m")]),
            Stage::Pure,
            dict("Monad", vec![Type::app(var("t"), var("m"))]),
        ),
    )));
    d.params.insert(p("MonadTrans"), vec![k_t.clone()]);
    d.classes.insert(
        p("MonadTrans"),
        Class {
            params: vec![Name::from("t")],
            supers: vec![quant_monad],
            methods: vec![],
        },
    );
    // Diamond subclasses: LeftTrans t => MonadTrans t, RightTrans t => MonadTrans t,
    // BothTrans t => (LeftTrans t, RightTrans t)
    d.params.insert(p("LeftTrans"), vec![k_t.clone()]);
    d.classes.insert(
        p("LeftTrans"),
        Class {
            params: vec![Name::from("t")],
            supers: vec![dict("MonadTrans", vec![var("t")])],
            methods: vec![],
        },
    );
    d.params.insert(p("RightTrans"), vec![k_t.clone()]);
    d.classes.insert(
        p("RightTrans"),
        Class {
            params: vec![Name::from("t")],
            supers: vec![dict("MonadTrans", vec![var("t")])],
            methods: vec![],
        },
    );
    d.params.insert(p("BothTrans"), vec![k_t.clone()]);
    d.classes.insert(
        p("BothTrans"),
        Class {
            params: vec![Name::from("t")],
            supers: vec![
                dict("LeftTrans", vec![var("t")]),
                dict("RightTrans", vec![var("t")]),
            ],
            methods: vec![],
        },
    );
    // A second class with a distinct quantified superclass whose head also matches
    // `Monad (t m)` (different premise `Applicative m => Monad (t m)`) for strict overlap testing.
    let alt_quant_monad = Type::Forall(Rc::new(Scheme::new(
        vec![(Name::from("n"), k_f)],
        Type::fun(
            dict("Applicative", vec![var("n")]),
            Stage::Pure,
            dict("Monad", vec![Type::app(var("t"), var("n"))]),
        ),
    )));
    d.params.insert(p("AltTrans"), vec![k_t]);
    d.classes.insert(
        p("AltTrans"),
        Class {
            params: vec![Name::from("t")],
            supers: vec![alt_quant_monad],
            methods: vec![],
        },
    );
    d.finish();
    d
}

#[test]
fn quantified_superclasses_elaborate_transitively_and_pass_core_checker() {
    let d = monad_trans_decls();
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

    let monad_term = entail(
        &d,
        &givens,
        &Constraint::new(p("Monad"), vec![tu_m.clone()]),
    )
    .expect("Monad (t (u m)) must resolve via chained quantified superclasses");
    let app_term = entail(
        &d,
        &givens,
        &Constraint::new(p("Applicative"), vec![tu_m.clone()]),
    )
    .expect("Applicative (t (u m)) must resolve transitively from quantified Monad");
    let func_term = entail(
        &d,
        &givens,
        &Constraint::new(p("Functor"), vec![tu_m.clone()]),
    )
    .expect("Functor (t (u m)) must resolve transitively from quantified Monad");

    for (label, term, target) in [
        ("Monad", monad_term, dict("Monad", vec![tu_m.clone()])),
        (
            "Applicative",
            app_term,
            dict("Applicative", vec![tu_m.clone()]),
        ),
        ("Functor", func_term, dict("Functor", vec![tu_m])),
    ] {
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
                    Type::fun(dict("Monad", vec![var("m")]), Stage::Pure, target),
                ),
            ),
        );
        Checker::new(&d)
            .check_top(&wrapped, &scheme)
            .unwrap_or_else(|err| panic!("elaborated {label} dictionary must type-check: {err}"));
    }

    let diamond_givens = vec![
        (
            Name::from("d_both"),
            Constraint::new(p("BothTrans"), vec![var("t")]),
        ),
        (
            Name::from("d_m"),
            Constraint::new(p("Monad"), vec![var("m")]),
        ),
    ];
    let diamond_q = Constraint::new(p("Monad"), vec![Type::app(var("t"), var("m"))]);
    assert!(
        entail(&d, &diamond_givens, &diamond_q).is_ok(),
        "alpha-equivalent quantified superclass diamond must collapse"
    );
}

#[test]
fn quantified_superclasses_enforce_strict_overlap_coherence() {
    let d = monad_trans_decls();
    let k_f = Kind::Arrow(Rc::new(Kind::Type), Rc::new(Kind::Type));
    let diamond_q = Constraint::new(p("Monad"), vec![Type::app(var("t"), var("m"))]);

    let conflict_givens = vec![
        (
            Name::from("d_mt"),
            Constraint::new(p("MonadTrans"), vec![var("t")]),
        ),
        (
            Name::from("d_alt"),
            Constraint::new(p("AltTrans"), vec![var("t")]),
        ),
        (
            Name::from("d_m"),
            Constraint::new(p("Monad"), vec![var("m")]),
        ),
    ];
    let err = entail(&d, &conflict_givens, &diamond_q)
        .expect_err("distinct quantified givens matching same head must conflict");
    assert!(matches!(err, ElabError::Ambiguous(_, ref cs) if cs.len() == 2));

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
    let overlap_givens = vec![
        (
            Name::from("d_mt"),
            Constraint::new(p("MonadTrans"), vec![Type::con("M", "MyT")]),
        ),
        (
            Name::from("d_m"),
            Constraint::new(p("Monad"), vec![var("m")]),
        ),
    ];
    let overlap_q = Constraint::new(p("Monad"), vec![Type::app(Type::con("M", "MyT"), var("m"))]);
    let err = entail(&d_global, &overlap_givens, &overlap_q)
        .expect_err("quantified given overlapping global instance must conflict");
    assert!(matches!(err, ElabError::Ambiguous(_, ref cs) if cs.len() == 2));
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
