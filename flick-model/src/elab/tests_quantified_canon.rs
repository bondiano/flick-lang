use std::rc::Rc;

use super::quantified_canon::canonicalize_quant_rule;
use super::tests::{base_decls, dict, p, var};
use super::tests_quantified::{add_unary_class, monad_trans_decls};
use super::*;
use crate::check::Checker;
use crate::types::{Caps, Kind, Scheme, Stage, Type, Var};

fn quant_super(var_name: &str, premises: &[&str], head_cls: &str, head_arg: Type) -> Type {
    let mut body = dict(head_cls, vec![head_arg]);
    for &prem in premises.iter().rev() {
        body = Type::fun(dict(prem, vec![var(var_name)]), Stage::Pure, body);
    }
    Type::Forall(Rc::new(Scheme::new(
        vec![(Name::from(var_name), Kind::Type)],
        body,
    )))
}

fn pq_decls() -> (Decls, Kind, Kind) {
    let mut d = base_decls();
    let k_f = Kind::Arrow(Rc::new(Kind::Type), Rc::new(Kind::Type));
    let k_t = Kind::Arrow(Rc::new(Kind::Type), Rc::new(k_f.clone()));

    add_unary_class(&mut d, "P", "a", Kind::Type, vec![]);
    add_unary_class(&mut d, "Q", "a", Kind::Type, vec![]);
    add_unary_class(&mut d, "R", "f", k_f.clone(), vec![]);

    let pq_super = quant_super("a", &["P", "Q"], "R", Type::app(var("t"), var("a")));
    let qp_super = quant_super("b", &["Q", "P"], "R", Type::app(var("t"), var("b")));
    let dup_super = quant_super("a", &["P", "P"], "R", Type::app(var("t"), var("a")));
    let single_super = quant_super("b", &["P"], "R", Type::app(var("t"), var("b")));

    add_unary_class(&mut d, "LeftPQ", "t", k_t.clone(), vec![pq_super]);
    add_unary_class(&mut d, "RightQP", "t", k_t.clone(), vec![qp_super]);
    add_unary_class(
        &mut d,
        "BothPQ",
        "t",
        k_t.clone(),
        vec![
            dict("LeftPQ", vec![var("t")]),
            dict("RightQP", vec![var("t")]),
        ],
    );
    add_unary_class(
        &mut d,
        "BothQP",
        "t",
        k_t.clone(),
        vec![
            dict("RightQP", vec![var("t")]),
            dict("LeftPQ", vec![var("t")]),
        ],
    );
    add_unary_class(&mut d, "DupPrem", "t", k_t.clone(), vec![dup_super]);
    add_unary_class(&mut d, "SinglePrem", "t", k_t.clone(), vec![single_super]);

    let k_g = Kind::Arrow(Rc::new(Kind::Type), Rc::new(k_t.clone()));
    let outer_left = quant_super("a", &["Q", "P"], "LeftPQ", Type::app(var("g"), var("a")));
    let outer_right = quant_super("b", &["P", "Q"], "RightQP", Type::app(var("g"), var("b")));
    add_unary_class(&mut d, "OuterLeft", "g", k_g.clone(), vec![outer_left]);
    add_unary_class(&mut d, "OuterRight", "g", k_g.clone(), vec![outer_right]);
    add_unary_class(
        &mut d,
        "OuterBoth",
        "g",
        k_g.clone(),
        vec![
            dict("OuterLeft", vec![var("g")]),
            dict("OuterRight", vec![var("g")]),
        ],
    );

    d.finish();
    (d, k_t, k_g)
}

#[test]
fn model_canonicalization_avoids_capture_and_normalizes_captures_and_shadowing() {
    let d = base_decls();

    // 1. Free `$q0` must never be captured into bound `$q0`.
    let free_q0 = canonicalize_quant_rule(
        &d,
        &[(Name::from("a"), Kind::Type)],
        &[Constraint::new(p("P"), vec![var("a")])],
        &Constraint::new(p("R"), vec![Type::Tuple(Rc::from([var("$q0"), var("a")]))]),
    );
    let free_q0_ren = canonicalize_quant_rule(
        &d,
        &[(Name::from("b"), Kind::Type)],
        &[Constraint::new(p("P"), vec![var("b")])],
        &Constraint::new(p("R"), vec![Type::Tuple(Rc::from([var("$q0"), var("b")]))]),
    );
    let diag = canonicalize_quant_rule(
        &d,
        &[(Name::from("a"), Kind::Type)],
        &[Constraint::new(p("P"), vec![var("a")])],
        &Constraint::new(p("R"), vec![Type::Tuple(Rc::from([var("a"), var("a")]))]),
    );
    assert_eq!(free_q0.obligation, free_q0_ren.obligation);
    assert_ne!(free_q0.obligation, diag.obligation);

    // 2. Capture-set bound variables normalize without BTreeSet name bias.
    let make_cap = |first: &str, second: &str| {
        let caps = Caps::atom(Var::Named(Name::from(first)))
            .union(&Caps::atom(Var::Named(Name::from(second))));
        let ty = Type::Captured(Rc::new(Type::con("Prelude", "Int")), caps);
        canonicalize_quant_rule(
            &d,
            &[
                (Name::from(first), Kind::Region),
                (Name::from(second), Kind::Region),
            ],
            &[Constraint::new(p("P"), vec![var(first)])],
            &Constraint::new(p("Q"), vec![Type::Tuple(Rc::from([ty, var(first)]))]),
        )
    };
    assert_eq!(make_cap("a", "z").obligation, make_cap("z", "a").obligation);

    // 3. Inner `Type::Forall` shadowing vs outer capture.
    let uses_outer = |outer: &str, inner: &str| {
        Type::Forall(Rc::new(Scheme::new(
            vec![(Name::from(inner), Kind::Type)],
            Type::fun(var(inner), Stage::Pure, var(outer)),
        )))
    };
    let shadows = |inner: &str| {
        Type::Forall(Rc::new(Scheme::new(
            vec![(Name::from(inner), Kind::Type)],
            Type::fun(var(inner), Stage::Pure, var(inner)),
        )))
    };
    let o1 = canonicalize_quant_rule(
        &d,
        &[(Name::from("a"), Kind::Type)],
        &[Constraint::new(p("P"), vec![uses_outer("a", "x")])],
        &Constraint::new(p("R"), vec![var("a")]),
    );
    let o2 = canonicalize_quant_rule(
        &d,
        &[(Name::from("b"), Kind::Type)],
        &[Constraint::new(p("P"), vec![uses_outer("b", "y")])],
        &Constraint::new(p("R"), vec![var("b")]),
    );
    let sh = canonicalize_quant_rule(
        &d,
        &[(Name::from("a"), Kind::Type)],
        &[Constraint::new(p("P"), vec![shadows("a")])],
        &Constraint::new(p("R"), vec![var("a")]),
    );
    assert_eq!(o1.obligation, o2.obligation);
    assert_ne!(o1.obligation, sh.obligation);
}

#[test]
fn model_canonicalization_preserves_unused_binders_kinds_and_free_vars() {
    let d = base_decls();
    let k_f = Kind::Arrow(Rc::new(Kind::Type), Rc::new(Kind::Type));
    let u_type = canonicalize_quant_rule(
        &d,
        &[(Name::from("a"), Kind::Type), (Name::from("u"), Kind::Type)],
        &[Constraint::new(p("P"), vec![var("a")])],
        &Constraint::new(p("R"), vec![var("a"), var("free_x")]),
    );
    let u_type_ren = canonicalize_quant_rule(
        &d,
        &[(Name::from("b"), Kind::Type), (Name::from("v"), Kind::Type)],
        &[Constraint::new(p("P"), vec![var("b")])],
        &Constraint::new(p("R"), vec![var("b"), var("free_x")]),
    );
    let u_none = canonicalize_quant_rule(
        &d,
        &[(Name::from("a"), Kind::Type)],
        &[Constraint::new(p("P"), vec![var("a")])],
        &Constraint::new(p("R"), vec![var("a"), var("free_x")]),
    );
    let u_hkt = canonicalize_quant_rule(
        &d,
        &[(Name::from("a"), Kind::Type), (Name::from("u"), k_f)],
        &[Constraint::new(p("P"), vec![var("a")])],
        &Constraint::new(p("R"), vec![var("a"), var("free_x")]),
    );
    let u_free = canonicalize_quant_rule(
        &d,
        &[(Name::from("a"), Kind::Type), (Name::from("u"), Kind::Type)],
        &[Constraint::new(p("P"), vec![var("a")])],
        &Constraint::new(p("R"), vec![var("a"), var("free_y")]),
    );
    assert_eq!(u_type.obligation, u_type_ren.obligation);
    assert_ne!(u_type.obligation, u_none.obligation);
    assert_ne!(u_type.obligation, u_hkt.obligation);
    assert_ne!(u_type.obligation, u_free.obligation);
}

#[test]
fn model_premise_permuted_diamonds_and_cross_abi_discharge_pass_core_checker() {
    let (d, k_t, _) = pq_decls();
    let ta = Type::app(var("t"), var("a"));

    // BothPQ and BothQP collapse and type-check in λFlick⁺ (which verifies exact
    // P vs Q argument slot order: swapped arguments would fail `check_top`!).
    for both_cls in ["BothPQ", "BothQP"] {
        let givens = vec![
            (
                Name::from("d_both"),
                Constraint::new(p(both_cls), vec![var("t")]),
            ),
            (Name::from("d_p"), Constraint::new(p("P"), vec![var("a")])),
            (Name::from("d_q"), Constraint::new(p("Q"), vec![var("a")])),
        ];
        let term = entail(&d, &givens, &Constraint::new(p("R"), vec![ta.clone()]))
            .unwrap_or_else(|e| panic!("{both_cls} must collapse premise-permuted diamond: {e:?}"));
        let wrapped = Term::lam("d_both", Term::lam("d_p", Term::lam("d_q", term)));
        let scheme = Scheme::new(
            vec![
                (Name::from("t"), k_t.clone()),
                (Name::from("a"), Kind::Type),
            ],
            Type::fun(
                dict(both_cls, vec![var("t")]),
                Stage::Pure,
                Type::fun(
                    dict("P", vec![var("a")]),
                    Stage::Pure,
                    Type::fun(
                        dict("Q", vec![var("a")]),
                        Stage::Pure,
                        dict("R", vec![ta.clone()]),
                    ),
                ),
            ),
        );
        Checker::new(&d)
            .check_top(&wrapped, &scheme)
            .unwrap_or_else(|e| panic!("{both_cls} elaborated term must preserve ABI: {e}"));
    }

    // Cross-ABI wanted quantified constraint: RightQP (`(Q, P) => R`) discharging
    // wanted `forall a. (P a, Q a) => R (t a)` synthesizes permuting lambda that
    // passes λFlick⁺ type checking!
    let wanted_pq = QuantConstraint::new(
        vec![(Name::from("a"), Kind::Type)],
        vec![
            Constraint::new(p("P"), vec![var("a")]),
            Constraint::new(p("Q"), vec![var("a")]),
        ],
        Constraint::new(p("R"), vec![ta.clone()]),
    );
    let perm_lam = entail_context(
        &d,
        &[(
            Name::from("d_right"),
            ContextConstraint::Atomic(Constraint::new(p("RightQP"), vec![var("t")])),
        )],
        &ContextConstraint::Quant(wanted_pq.clone()),
    )
    .expect("RightQP must discharge permuted wanted (P, Q) => R");
    let wrapped_lam = Term::lam("d_right", perm_lam);
    let lam_scheme = Scheme::new(
        vec![(Name::from("t"), k_t)],
        Type::fun(
            dict("RightQP", vec![var("t")]),
            Stage::Pure,
            wanted_pq.to_dict_type(),
        ),
    );
    Checker::new(&d)
        .check_top(&wrapped_lam, &lam_scheme)
        .expect("cross-ABI permuting lambda must pass λFlick⁺ core checker");
}

#[test]
fn model_nested_permuted_diamonds_and_duplicate_arity_mismatch() {
    let (d, _, k_g) = pq_decls();
    let ta = Type::app(var("t"), var("a"));

    // Nested quantified diamond with reused binder names and permuted premises at both levels.
    let gxy = Type::app(Type::app(var("g"), var("x")), var("y"));
    let nested_givens = vec![
        (
            Name::from("d_outer"),
            Constraint::new(p("OuterBoth"), vec![var("g")]),
        ),
        (Name::from("d_px"), Constraint::new(p("P"), vec![var("x")])),
        (Name::from("d_qx"), Constraint::new(p("Q"), vec![var("x")])),
        (Name::from("d_py"), Constraint::new(p("P"), vec![var("y")])),
        (Name::from("d_qy"), Constraint::new(p("Q"), vec![var("y")])),
    ];
    let nested_term = entail(
        &d,
        &nested_givens,
        &Constraint::new(p("R"), vec![gxy.clone()]),
    )
    .expect("nested OuterBoth diamond must collapse and resolve");
    let wrapped_nested = Term::lam(
        "d_outer",
        Term::lam(
            "d_px",
            Term::lam("d_qx", Term::lam("d_py", Term::lam("d_qy", nested_term))),
        ),
    );
    let nested_scheme = Scheme::new(
        vec![
            (Name::from("g"), k_g),
            (Name::from("x"), Kind::Type),
            (Name::from("y"), Kind::Type),
        ],
        Type::fun(
            dict("OuterBoth", vec![var("g")]),
            Stage::Pure,
            Type::fun(
                dict("P", vec![var("x")]),
                Stage::Pure,
                Type::fun(
                    dict("Q", vec![var("x")]),
                    Stage::Pure,
                    Type::fun(
                        dict("P", vec![var("y")]),
                        Stage::Pure,
                        Type::fun(dict("Q", vec![var("y")]), Stage::Pure, dict("R", vec![gxy])),
                    ),
                ),
            ),
        ),
    );
    Checker::new(&d)
        .check_top(&wrapped_nested, &nested_scheme)
        .expect("nested permuted diamond term must pass λFlick⁺ core checker");

    // Unsupported duplicate premise arity mismatch rejects deterministically in BOTH orders.
    for (first, second) in [("DupPrem", "SinglePrem"), ("SinglePrem", "DupPrem")] {
        let bad = vec![
            (Name::from("d_1"), Constraint::new(p(first), vec![var("t")])),
            (
                Name::from("d_2"),
                Constraint::new(p(second), vec![var("t")]),
            ),
            (Name::from("d_p"), Constraint::new(p("P"), vec![var("a")])),
        ];
        let err = entail(&d, &bad, &Constraint::new(p("R"), vec![ta.clone()]))
            .expect_err("duplicate premise arity mismatch must be rejected");
        assert!(matches!(err, ElabError::Ambiguous(_, ref cs) if cs.len() == 2));
    }
}

#[test]
fn model_explicit_dictionary_diamonds_reject_conflict_in_all_orders() {
    let d = monad_trans_decls();
    let tm = Type::app(var("t"), var("m"));
    let q_monad = ContextConstraint::Atomic(Constraint::new(p("Monad"), vec![tm.clone()]));
    let q_functor = ContextConstraint::Atomic(Constraint::new(p("Functor"), vec![tm]));
    let d_m = (
        Name::from("d_m"),
        ContextConstraint::Atomic(Constraint::new(p("Monad"), vec![var("m")])),
        EvidenceTrust::Coherent,
    );

    // 1. Two separate explicit dictionaries (`LeftTrans` + `RightTrans`) in BOTH orders.
    for (first, second) in [("LeftTrans", "RightTrans"), ("RightTrans", "LeftTrans")] {
        let givens = vec![
            (
                Name::from("k_1"),
                ContextConstraint::Atomic(Constraint::new(p(first), vec![var("t")])),
                EvidenceTrust::Explicit,
            ),
            (
                Name::from("k_2"),
                ContextConstraint::Atomic(Constraint::new(p(second), vec![var("t")])),
                EvidenceTrust::Explicit,
            ),
            d_m.clone(),
        ];
        let err = entail_context_with_trust(&d, &givens, &q_monad)
            .expect_err("separate explicit dicts must conflict");
        assert!(matches!(err, ElabError::Ambiguous(_, ref cs) if cs.len() == 2));
    }

    // 2. Single explicit `BothTrans` diamond rejects both direct Monad AND transitive Functor.
    let explicit_both = vec![
        (
            Name::from("k_both"),
            ContextConstraint::Atomic(Constraint::new(p("BothTrans"), vec![var("t")])),
            EvidenceTrust::Explicit,
        ),
        d_m.clone(),
    ];
    for query in [&q_monad, &q_functor] {
        let err = entail_context_with_trust(&d, &explicit_both, query)
            .expect_err("explicit BothTrans diamond must reject direct & transitive targets");
        assert!(matches!(err, ElabError::Ambiguous(_, ref cs) if cs.len() == 2));
    }

    // 3. Explicit `LeftTrans` alongside coherent `RightTrans` rejects in BOTH orders.
    for (t1, t2) in [
        (EvidenceTrust::Explicit, EvidenceTrust::Coherent),
        (EvidenceTrust::Coherent, EvidenceTrust::Explicit),
    ] {
        let givens = vec![
            (
                Name::from("d_left"),
                ContextConstraint::Atomic(Constraint::new(p("LeftTrans"), vec![var("t")])),
                t1,
            ),
            (
                Name::from("d_right"),
                ContextConstraint::Atomic(Constraint::new(p("RightTrans"), vec![var("t")])),
                t2,
            ),
            d_m.clone(),
        ];
        let err = entail_context_with_trust(&d, &givens, &q_monad)
            .expect_err("explicit + coherent diamond must conflict regardless of order");
        assert!(matches!(err, ElabError::Ambiguous(_, ref cs) if cs.len() == 2));
    }

    // 4. Positive control: single explicit `LeftTrans` succeeds for both Monad & Functor.
    let single_explicit = vec![
        (
            Name::from("k_left"),
            ContextConstraint::Atomic(Constraint::new(p("LeftTrans"), vec![var("t")])),
            EvidenceTrust::Explicit,
        ),
        d_m,
    ];
    assert!(entail_context_with_trust(&d, &single_explicit, &q_monad).is_ok());
    assert!(entail_context_with_trust(&d, &single_explicit, &q_functor).is_ok());
}
