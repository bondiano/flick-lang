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
