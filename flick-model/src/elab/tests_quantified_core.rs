//! Cross-checks between production `flick-core` and the reference λFlick⁺ model
//! on quantified superclass coherence (positive diamonds, stacked transformers,
//! quant-to-quant, negative diamonds, quant-vs-global overlap, cycles, Paterson).

use std::rc::Rc;

use super::tests::{base_decls, dict, p, var};
use super::tests_quantified::{add_unary_class, monad_trans_decls};
use super::*;
use crate::check::Checker;
use crate::decls::Class;
use crate::run;
use crate::types::{Kind, Scheme, Stage, Type};

#[test]
fn stacked_three_level_transformer_evidence_typechecks() {
    let d = monad_trans_decls();
    let k_f = Kind::Arrow(Rc::new(Kind::Type), Rc::new(Kind::Type));
    let k_t = Kind::Arrow(Rc::new(k_f.clone()), Rc::new(k_f.clone()));

    let stacked_givens = vec![
        (
            Name::from("d_t"),
            Constraint::new(p("MonadTrans"), vec![var("t")]),
        ),
        (
            Name::from("d_u"),
            Constraint::new(p("MonadTrans"), vec![var("u")]),
        ),
        (
            Name::from("d_v"),
            Constraint::new(p("MonadTrans"), vec![var("v")]),
        ),
        (
            Name::from("d_m"),
            Constraint::new(p("Monad"), vec![var("m")]),
        ),
    ];
    let tuvm = Type::app(var("t"), Type::app(var("u"), Type::app(var("v"), var("m"))));
    let stacked_term = entail(
        &d,
        &stacked_givens,
        &Constraint::new(p("Functor"), vec![tuvm.clone()]),
    )
    .expect("3-level stacked MonadTrans must resolve Functor (t (u (v m)))");
    let stacked_wrapped = Term::lam(
        "d_t",
        Term::lam("d_u", Term::lam("d_v", Term::lam("d_m", stacked_term))),
    );
    let stacked_scheme = Scheme::new(
        vec![
            (Name::from("t"), k_t.clone()),
            (Name::from("u"), k_t.clone()),
            (Name::from("v"), k_t),
            (Name::from("m"), k_f),
        ],
        Type::fun(
            dict("MonadTrans", vec![var("t")]),
            Stage::Pure,
            Type::fun(
                dict("MonadTrans", vec![var("u")]),
                Stage::Pure,
                Type::fun(
                    dict("MonadTrans", vec![var("v")]),
                    Stage::Pure,
                    Type::fun(
                        dict("Monad", vec![var("m")]),
                        Stage::Pure,
                        dict("Functor", vec![tuvm]),
                    ),
                ),
            ),
        ),
    );
    Checker::new(&d)
        .check_top(&stacked_wrapped, &stacked_scheme)
        .expect("3-level stacked transformer dictionary must type-check");
}

#[test]
fn hygienic_binder_freshening_avoids_capture() {
    // `Outer a` has `forall u. Aux u => Mid a u`
    // `Mid a b` has `forall u. Inner u => Target a b u`
    // Inner binder `u` collides with outer binder `u` occurring in `Aux u`.
    let mut dh = base_decls();
    add_unary_class(&mut dh, "Aux", "x", Kind::Type, vec![]);
    add_unary_class(&mut dh, "Inner", "x", Kind::Type, vec![]);
    dh.params
        .insert(p("Target"), vec![Kind::Type, Kind::Type, Kind::Type]);
    dh.classes.insert(
        p("Target"),
        Class {
            params: vec![Name::from("a"), Name::from("b"), Name::from("c")],
            supers: vec![],
            fundeps: vec![],
            methods: vec![],
        },
    );
    let mid_super = Type::Forall(Rc::new(Scheme::new(
        vec![(Name::from("u"), Kind::Type)],
        Type::fun(
            dict("Inner", vec![var("u")]),
            Stage::Pure,
            dict("Target", vec![var("a"), var("b"), var("u")]),
        ),
    )));
    dh.params.insert(p("Mid"), vec![Kind::Type, Kind::Type]);
    dh.classes.insert(
        p("Mid"),
        Class {
            params: vec![Name::from("a"), Name::from("b")],
            supers: vec![mid_super],
            fundeps: vec![],
            methods: vec![],
        },
    );
    let outer_super = Type::Forall(Rc::new(Scheme::new(
        vec![(Name::from("u"), Kind::Type)],
        Type::fun(
            dict("Aux", vec![var("u")]),
            Stage::Pure,
            dict("Mid", vec![var("a"), var("u")]),
        ),
    )));
    add_unary_class(&mut dh, "Outer", "a", Kind::Type, vec![outer_super]);
    dh.finish();

    let h_givens = vec![
        (
            Name::from("d_o"),
            Constraint::new(p("Outer"), vec![var("x")]),
        ),
        (Name::from("d_a"), Constraint::new(p("Aux"), vec![var("y")])),
        (
            Name::from("d_i"),
            Constraint::new(p("Inner"), vec![var("z")]),
        ),
    ];
    let h_term = entail(
        &dh,
        &h_givens,
        &Constraint::new(p("Target"), vec![var("x"), var("y"), var("z")]),
    )
    .expect("hygienic binder freshening must avoid capturing outer `u` in `Aux u`");
    let h_wrapped = Term::lam("d_o", Term::lam("d_a", Term::lam("d_i", h_term)));
    let h_scheme = Scheme::new(
        vec![
            (Name::from("x"), Kind::Type),
            (Name::from("y"), Kind::Type),
            (Name::from("z"), Kind::Type),
        ],
        Type::fun(
            dict("Outer", vec![var("x")]),
            Stage::Pure,
            Type::fun(
                dict("Aux", vec![var("y")]),
                Stage::Pure,
                Type::fun(
                    dict("Inner", vec![var("z")]),
                    Stage::Pure,
                    dict("Target", vec![var("x"), var("y"), var("z")]),
                ),
            ),
        ),
    );
    Checker::new(&dh)
        .check_top(&h_wrapped, &h_scheme)
        .expect("hygienically freshened quant-to-quant dictionary must type-check");
}

#[test]
fn quant_coherence_rejects_cycles_nested_forall_and_paterson_and_closure_terminates() {
    let k_f = Kind::Arrow(Rc::new(Kind::Type), Rc::new(Kind::Type));
    let k_t = Kind::Arrow(Rc::new(k_f.clone()), Rc::new(k_f.clone()));

    // 1. Cyclic quantified superclass: CycleA <-> CycleB
    let mut d_cyc = base_decls();
    add_unary_class(
        &mut d_cyc,
        "CycleA",
        "t",
        k_t.clone(),
        vec![Type::Forall(Rc::new(Scheme::new(
            vec![(Name::from("m"), k_f.clone())],
            dict("CycleB", vec![var("t")]),
        )))],
    );
    add_unary_class(
        &mut d_cyc,
        "CycleB",
        "t",
        k_t.clone(),
        vec![Type::Forall(Rc::new(Scheme::new(
            vec![(Name::from("m"), k_f.clone())],
            dict("CycleA", vec![var("t")]),
        )))],
    );
    d_cyc.finish();
    let cyc_errs = check_quant_coherence(&d_cyc).expect_err("cyclic quantified supers must fail");
    assert!(
        cyc_errs
            .iter()
            .any(|e| matches!(e, QuantCoherenceError::SuperclassCycle(_))),
        "expected SuperclassCycle, got {cyc_errs:?}"
    );
    let cyc_givens = vec![(
        Name::from("d_a"),
        Constraint::new(p("CycleA"), vec![var("t")]),
    )];
    assert!(
        entail(
            &d_cyc,
            &cyc_givens,
            &Constraint::new(p("CycleB"), vec![var("t")])
        )
        .is_ok()
    );

    // 2. Nested `forall` inside quantified superclass body
    let mut d_nested = monad_trans_decls();
    let nested = Type::Forall(Rc::new(Scheme::new(
        vec![(Name::from("m"), k_f.clone())],
        Type::Forall(Rc::new(Scheme::new(
            vec![(Name::from("n"), k_f.clone())],
            dict("Monad", vec![Type::app(var("t"), var("n"))]),
        ))),
    )));
    add_unary_class(&mut d_nested, "NestedQ", "t", k_t.clone(), vec![nested]);
    d_nested.finish();
    let nested_errs = check_quant_coherence(&d_nested).expect_err("nested forall must fail");
    assert!(
        nested_errs
            .iter()
            .any(|e| matches!(e, QuantCoherenceError::NestedQuantifiedSuperclass { .. })),
        "expected NestedQuantifiedSuperclass, got {nested_errs:?}"
    );

    // 3. Paterson violation: self-sized premise `Monad (t m) => Monad (t m)`
    let mut d_pat = monad_trans_decls();
    let bad_pat = Type::Forall(Rc::new(Scheme::new(
        vec![(Name::from("m"), k_f)],
        Type::fun(
            dict("Monad", vec![Type::app(var("t"), var("m"))]),
            Stage::Pure,
            dict("Monad", vec![Type::app(var("t"), var("m"))]),
        ),
    )));
    add_unary_class(&mut d_pat, "BadPaterson", "t", k_t, vec![bad_pat]);
    d_pat.finish();
    let pat_errs = check_quant_coherence(&d_pat).expect_err("Paterson violation must fail");
    assert!(
        pat_errs
            .iter()
            .any(|e| matches!(e, QuantCoherenceError::PatersonViolation { .. })),
        "expected PatersonViolation, got {pat_errs:?}"
    );
}

#[test]
fn cross_check_flick_core_and_model_accept_valid_quantified_programs() {
    // 1. Positive α-equivalent diamond in BOTH superclass orders compiles in flick-core AND
    //    passes the reference λFlick⁺ model type checker (`run::check`).
    for supers in ["(LeftTrans t, RightTrans t)", "(RightTrans t, LeftTrans t)"] {
        let src = format!(
            r"
module Main exposing (use_both, use_functor)

class (forall m. Monad m => Monad (t m)) => LeftTrans t =
  left_lift : forall m a. Monad m => m a -> t m a

class (forall n. Monad n => Monad (t n)) => RightTrans t =
  right_lift : forall n a. Monad n => n a -> t n a

class {supers} => BothTrans t =
  both_tag : String

use_both : (BothTrans t, Monad m) => m Int -> t m Int
let use_both ma = do {{
  x <- left_lift ma
  pure (x + 1)
}}

use_functor : (BothTrans t, Monad m) => m Int -> t m Int
let use_functor ma = map (+ 1) (right_lift ma)
"
        );
        let modules = run::compile_source(&src).unwrap_or_else(|e| {
            panic!("flick-core must accept α-equivalent diamond {supers}: {e}")
        });
        let prog = run::program(&modules);
        let model_errs = run::check(&modules, &prog);
        assert!(
            model_errs.is_empty(),
            "flick-model λFlick⁺ checker must accept elaborated diamond {supers}: {model_errs:?}"
        );
    }

    // 2. Stacked transformers and quant-to-quant (`MetaTrans -> MonadTrans -> Monad -> Functor`).
    for (label, src) in [
        (
            "stacked",
            r"
module Main exposing (stacked)

class (forall m. Monad m => Monad (t m)) => MonadTrans t =
  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c

stacked : (MonadTrans t, MonadTrans u, Monad m) => (m Int)^c -> (t (u m) Int)^c
let stacked ma = map (+ 1) (do {
  x <- lift (lift ma)
  pure x
})
",
        ),
        (
            "quant-to-quant",
            r"
module Main exposing (meta_use)

class (forall m. Monad m => Monad (t m)) => MonadTrans t =
  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c

class (forall u. MonadTrans u => MonadTrans (g u)) => MetaTrans g =
  meta_tag : String

meta_use : (MetaTrans g, MonadTrans u, Monad m) => (m Int)^c -> (g u m Int)^c
let meta_use ma = map (+ 1) (do {
  x <- lift ma
  pure x
})
",
        ),
    ] {
        let mods = run::compile_source(src)
            .unwrap_or_else(|e| panic!("flick-core must accept {label}: {e}"));
        let prog = run::program(&mods);
        let errs = run::check(&mods, &prog);
        assert!(
            errs.is_empty(),
            "flick-model λFlick⁺ checker must accept {label}: {errs:?}"
        );
    }
}

#[test]
fn cross_check_flick_core_rejects_quantified_coherence_violations() {
    let cases = [
        (
            "negative diamond",
            "FLICK-C003",
            r"
module Main exposing (use_bad)

class (forall m. Monad m => Monad (t m)) => LeftTrans t =
  left_lift : forall m a. Monad m => m a -> t m a

class (forall n. Applicative n => Monad (t n)) => AltTrans t =
  alt_lift : forall n a. Applicative n => n a -> t n a

class (LeftTrans t, AltTrans t) => BadBoth t =
  bad_tag : String

use_bad : (BadBoth t, Monad m) => m Int -> t m Int
let use_bad ma = do {
  x <- left_lift ma
  pure (x + 1)
}
",
        ),
        (
            "quant-vs-global overlap",
            "FLICK-C003",
            r"
module Main exposing (overlap)

class (forall m. Monad m => Monad (t m)) => MonadTrans t =
  lift : forall m a. Monad m => m a -> t m a

type BoxT (m : Type -> Type) a = BoxT (m a)

instance Functor m => Functor (BoxT m) =
  let map f (BoxT ma) = BoxT (map f ma)

instance Applicative m => Applicative (BoxT m) =
  let pure x = BoxT (pure x)
  let map2 f (BoxT ma) (BoxT mb) = BoxT (map2 f ma mb)

instance Monad m => Monad (BoxT m) =
  let flat_map f (BoxT ma) = BoxT (flat_map (fun a -> match f a { BoxT mb -> mb }) ma)

overlap : (MonadTrans BoxT, Monad m) => m Int -> BoxT m Int
let overlap ma = do {
  x <- lift ma
  pure (x + 1)
}
",
        ),
        (
            "cyclic quantified superclasses",
            "FLICK-C008",
            r"
module Main exposing (CycleA(..), CycleB(..))

class (forall m. Monad m => CycleB t) => CycleA t =
  a_tag : String

class (forall m. Monad m => CycleA t) => CycleB t =
  b_tag : String
",
        ),
        (
            "Paterson violation",
            "FLICK-C007",
            r"
module Main exposing (BadPat(..))

class (forall m. Monad (t m) => Monad (t m)) => BadPat t =
  bad_tag : String
",
        ),
    ];

    for (label, expected_code, src) in cases {
        let err = run::compile_source(src)
            .err()
            .unwrap_or_else(|| panic!("flick-core must reject {label}"));
        assert!(
            err.contains(expected_code),
            "{label}: expected {expected_code}, got: {err}"
        );
    }
}
