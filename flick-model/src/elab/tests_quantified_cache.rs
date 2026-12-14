use std::rc::Rc;

use super::tests::{dict, p, var};
use super::tests_quantified::monad_trans_decls;
use super::*;
use crate::check::Checker;
use crate::types::{Kind, Scheme, Stage, Type};

fn quant_app_bindings(term: &Term) -> (&str, &str, &str) {
    match term {
        Term::App(func, arg) => match (func.as_ref(), arg.as_ref()) {
            (Term::Field(recv, slot), Term::Var(base)) => match recv.as_ref() {
                Term::Var(trans) => (trans.as_ref(), slot.as_ref(), base.as_ref()),
                other => panic!("expected Var receiver, got {other:?}"),
            },
            other => panic!("expected Field(Var, slot) applied to Var, got {other:?}"),
        },
        other => panic!("expected App, got {other:?}"),
    }
}

#[test]
fn scope_binding_identity_alpha_renaming_missing_and_overlap_agree_with_solver_contract() {
    let d = monad_trans_decls();
    let k_f = Kind::Arrow(Rc::new(Kind::Type), Rc::new(Kind::Type));
    let k_t = Kind::Arrow(Rc::new(k_f.clone()), Rc::new(k_f.clone()));

    let goal_tm = Constraint::new(p("Monad"), vec![Type::app(var("t"), var("m"))]);
    let goal_sn = Constraint::new(p("Monad"), vec![Type::app(var("s"), var("n"))]);

    // Scope A: MonadTrans t, Monad m -> selects d_mt.$Monad d_m
    let scope_a = vec![
        (
            Name::from("d_mt"),
            Constraint::new(p("MonadTrans"), vec![var("t")]),
        ),
        (
            Name::from("d_m"),
            Constraint::new(p("Monad"), vec![var("m")]),
        ),
    ];
    let term_a = entail(&d, &scope_a, &goal_tm).expect("Scope A must solve");
    assert_eq!(quant_app_bindings(&term_a), ("d_mt", "$Monad", "d_m"));

    // Alpha-renamed Scope A': MonadTrans s, Monad n -> selects d_ms.$Monad d_n (hygienic rebinding)
    let scope_a_alpha = vec![
        (
            Name::from("d_ms"),
            Constraint::new(p("MonadTrans"), vec![var("s")]),
        ),
        (
            Name::from("d_n"),
            Constraint::new(p("Monad"), vec![var("n")]),
        ),
    ];
    let term_alpha = entail(&d, &scope_a_alpha, &goal_sn).expect("Scope A' must solve");
    assert_eq!(quant_app_bindings(&term_alpha), ("d_ms", "$Monad", "d_n"));

    // Scope B: RightTrans t, Monad m -> same canonical goal Monad (t m), distinct evidence binding
    let scope_b = vec![
        (
            Name::from("d_rt"),
            Constraint::new(p("RightTrans"), vec![var("t")]),
        ),
        (
            Name::from("d_m"),
            Constraint::new(p("Monad"), vec![var("m")]),
        ),
    ];
    let term_b = entail(&d, &scope_b, &goal_tm).expect("Scope B must solve");
    assert_eq!(quant_app_bindings(&term_b), ("d_rt", "$Monad", "d_m"));
    assert_ne!(quant_app_bindings(&term_a), quant_app_bindings(&term_b));

    // Scope C: MonadTrans t + AltTrans t (distinct quantified premises) -> strict overlap error
    let scope_c = vec![
        (
            Name::from("d_mt"),
            Constraint::new(p("MonadTrans"), vec![var("t")]),
        ),
        (
            Name::from("d_at"),
            Constraint::new(p("AltTrans"), vec![var("t")]),
        ),
        (
            Name::from("d_m"),
            Constraint::new(p("Monad"), vec![var("m")]),
        ),
    ];
    assert!(
        entail(&d, &scope_c, &goal_tm).is_err(),
        "Scope C with two distinct quantified rules must reject"
    );

    // Missing base Monad m -> must fail cleanly
    let scope_missing = vec![(
        Name::from("d_mt"),
        Constraint::new(p("MonadTrans"), vec![var("t")]),
    )];
    assert!(
        entail(&d, &scope_missing, &goal_tm).is_err(),
        "missing base Monad m must fail"
    );

    // Type-check both Scope A and Scope B elaborations in the core model checker
    for (binding, class_name, term) in [
        ("d_mt", "MonadTrans", term_a),
        ("d_rt", "RightTrans", term_b),
    ] {
        let wrapped = Term::lam(binding, Term::lam("d_m", term));
        let scheme = Scheme::new(
            vec![
                (Name::from("t"), k_t.clone()),
                (Name::from("m"), k_f.clone()),
            ],
            Type::fun(
                dict(class_name, vec![var("t")]),
                Stage::Pure,
                Type::fun(
                    dict("Monad", vec![var("m")]),
                    Stage::Pure,
                    dict("Monad", vec![Type::app(var("t"), var("m"))]),
                ),
            ),
        );
        Checker::new(&d)
            .check_top(&wrapped, &scheme)
            .expect("elaborated dictionary must type-check in model");
    }
}
