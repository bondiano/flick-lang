//! Reference λFlick⁺ model tests and `flick-core` cross-checks for higher-order
//! transformer composition (`ComposeT`) and deep quantified evidence stacks (#1981).

use std::rc::Rc;

use super::tests::{add_instance, dict, p, var};
use super::tests_quantified::monad_trans_decls;
use super::*;
use crate::check::Checker;
use crate::run;
use crate::types::{Kind, Scheme, Stage, Type};

fn compose_t_decls() -> (Decls, Kind, Kind) {
    let mut d = monad_trans_decls();
    let k_f = Kind::Arrow(Rc::new(Kind::Type), Rc::new(Kind::Type));
    let k_t = Kind::Arrow(Rc::new(k_f.clone()), Rc::new(k_f.clone()));

    // `ComposeT : T -> T -> F -> Type -> Type` (type constructor taking two transformers)
    d.params.insert(
        p("ComposeT"),
        vec![k_t.clone(), k_t.clone(), k_f.clone(), Kind::Type],
    );
    d.params
        .insert(p("ReaderT"), vec![Kind::Type, k_f.clone(), Kind::Type]);
    d.params
        .insert(p("ExceptT"), vec![Kind::Type, k_f.clone(), Kind::Type]);
    d.params.insert(p("Identity"), vec![Kind::Type]);
    d.params.insert(p("BadT"), vec![k_f.clone(), Kind::Type]);
    d.params.insert(p("NoMonad"), vec![Kind::Type]);

    let compose_tu = Type::app(Type::app(Type::con("M", "ComposeT"), var("t")), var("u"));
    let compose_tum = Type::app(compose_tu.clone(), var("m"));
    let vars_tum = vec![("t", k_t.clone()), ("u", k_t.clone()), ("m", k_f.clone())];
    let ctx_tum = vec![
        Constraint::new(p("MonadTrans"), vec![var("t")]),
        Constraint::new(p("MonadTrans"), vec![var("u")]),
        Constraint::new(p("Monad"), vec![var("m")]),
    ];

    add_instance(
        &mut d,
        "inst_functor_composet",
        &vars_tum,
        ctx_tum.clone(),
        Constraint::new(p("Functor"), vec![compose_tum.clone()]),
    );
    add_instance(
        &mut d,
        "inst_applicative_composet",
        &vars_tum,
        ctx_tum.clone(),
        Constraint::new(p("Applicative"), vec![compose_tum.clone()]),
    );
    add_instance(
        &mut d,
        "inst_monad_composet",
        &vars_tum,
        ctx_tum,
        Constraint::new(p("Monad"), vec![compose_tum]),
    );
    add_instance(
        &mut d,
        "inst_monadtrans_composet",
        &[("t", k_t.clone()), ("u", k_t.clone())],
        vec![
            Constraint::new(p("MonadTrans"), vec![var("t")]),
            Constraint::new(p("MonadTrans"), vec![var("u")]),
        ],
        Constraint::new(p("MonadTrans"), vec![compose_tu]),
    );

    // Concrete transformers: Identity, ReaderT, ExceptT
    let id_con = Type::con("M", "Identity");
    for cls in ["Functor", "Applicative", "Monad"] {
        add_instance(
            &mut d,
            &format!("inst_{cls}_identity"),
            &[],
            vec![],
            Constraint::new(p(cls), vec![id_con.clone()]),
        );
    }
    for con in ["ReaderT", "ExceptT"] {
        let t_r = Type::app(Type::con("M", con), var("r"));
        let t_rm = Type::app(t_r.clone(), var("m"));
        for cls in ["Functor", "Applicative", "Monad"] {
            add_instance(
                &mut d,
                &format!("inst_{cls}_{con}"),
                &[("r", Kind::Type), ("m", k_f.clone())],
                vec![Constraint::new(p("Monad"), vec![var("m")])],
                Constraint::new(p(cls), vec![t_rm.clone()]),
            );
        }
        add_instance(
            &mut d,
            &format!("inst_monadtrans_{con}"),
            &[("r", Kind::Type)],
            vec![],
            Constraint::new(p("MonadTrans"), vec![t_r]),
        );
    }

    d.finish();
    (d, k_f, k_t)
}

fn compose(t: Type, u: Type) -> Type {
    Type::app(Type::app(Type::con("M", "ComposeT"), t), u)
}

fn check_three_layer_dict(
    d: &Decls,
    k_f: &Kind,
    k_t: &Kind,
    givens: &[(Name, Constraint)],
    label: &str,
    cls: &str,
    arg: Type,
) {
    let term = entail(d, givens, &Constraint::new(p(cls), vec![arg.clone()]))
        .unwrap_or_else(|e| panic!("ComposeT ({label}) {cls} must elaborate: {e:?}"));
    let wrapped = Term::lam(
        "d_t",
        Term::lam("d_u", Term::lam("d_v", Term::lam("d_m", term))),
    );
    let scheme = Scheme::new(
        vec![
            (Name::from("t"), k_t.clone()),
            (Name::from("u"), k_t.clone()),
            (Name::from("v"), k_t.clone()),
            (Name::from("m"), k_f.clone()),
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
                        dict(cls, vec![arg]),
                    ),
                ),
            ),
        ),
    );
    Checker::new(d)
        .check_top(&wrapped, &scheme)
        .unwrap_or_else(|e| panic!("ComposeT ({label}) {cls} dict must type-check: {e}"));
}

#[test]
fn compose_t_both_parenthesizations_elaborate_and_pass_core_checker() {
    let (d, k_f, k_t) = compose_t_decls();
    assert_eq!(
        check_quant_coherence(&d),
        Ok(()),
        "ComposeT declaration hierarchy must satisfy check_quant_coherence"
    );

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
            Name::from("d_v"),
            Constraint::new(p("MonadTrans"), vec![var("v")]),
        ),
        (
            Name::from("d_m"),
            Constraint::new(p("Monad"), vec![var("m")]),
        ),
    ];

    let left_tr = compose(compose(var("t"), var("u")), var("v"));
    let right_tr = compose(var("t"), compose(var("u"), var("v")));

    for (label, tr) in [("left", left_tr), ("right", right_tr)] {
        check_three_layer_dict(&d, &k_f, &k_t, &givens, label, "MonadTrans", tr.clone());
        let tr_m = Type::app(tr, var("m"));
        for cls in ["Monad", "Applicative", "Functor"] {
            check_three_layer_dict(&d, &k_f, &k_t, &givens, label, cls, tr_m.clone());
        }
    }
}

#[test]
fn model_bounded_depth_direct_stacks_and_exact_depth_limit() {
    let (d, k_f, k_t) = compose_t_decls();

    // Direct nested quantified stack `t^depth m`:
    // Depths 1, 2, 4, 8, 16, 32 elaborate AND pass the λFlick⁺ core Checker on a
    // default 2 MiB debug test stack.
    let givens = vec![
        (
            Name::from("d_t"),
            Constraint::new(p("MonadTrans"), vec![var("t")]),
        ),
        (
            Name::from("d_m"),
            Constraint::new(p("Monad"), vec![var("m")]),
        ),
    ];
    for depth in [1usize, 2, 4, 8, 16, 32] {
        let mut stack = var("m");
        for _ in 0..depth {
            stack = Type::app(var("t"), stack);
        }
        let term = entail(
            &d,
            &givens,
            &Constraint::new(p("Monad"), vec![stack.clone()]),
        )
        .unwrap_or_else(|e| panic!("direct model stack depth={depth} must elaborate: {e:?}"));
        let wrapped = Term::lam("d_t", Term::lam("d_m", term));
        let scheme = Scheme::new(
            vec![
                (Name::from("t"), k_t.clone()),
                (Name::from("m"), k_f.clone()),
            ],
            Type::fun(
                dict("MonadTrans", vec![var("t")]),
                Stage::Pure,
                Type::fun(
                    dict("Monad", vec![var("m")]),
                    Stage::Pure,
                    dict("Monad", vec![stack]),
                ),
            ),
        );
        Checker::new(&d)
            .check_top(&wrapped, &scheme)
            .unwrap_or_else(|e| panic!("direct model stack depth={depth} must type-check: {e}"));
    }

    // Exact model entailment boundary (`MAX_ENTAIL_DEPTH = 64`, `depth >= 64` guard):
    // depth=63 entails cleanly; depth=64 hits `ElabError::DepthLimit` without stack overflow.
    let mut stack63 = var("m");
    for _ in 0..63 {
        stack63 = Type::app(var("t"), stack63);
    }
    assert!(
        entail(&d, &givens, &Constraint::new(p("Monad"), vec![stack63])).is_ok(),
        "direct model stack depth=63 must succeed within MAX_ENTAIL_DEPTH=64"
    );

    let mut stack64 = var("m");
    for _ in 0..64 {
        stack64 = Type::app(var("t"), stack64);
    }
    let err = entail(&d, &givens, &Constraint::new(p("Monad"), vec![stack64]))
        .expect_err("direct model stack depth=64 must hit MAX_ENTAIL_DEPTH=64");
    assert!(
        matches!(err, ElabError::DepthLimit(_)),
        "expected ElabError::DepthLimit at depth=64, got {err:?}"
    );
}

#[test]
fn model_compose_t_linear_vs_balanced_depth_limits() {
    let (d, k_f, k_t) = compose_t_decls();
    let givens = vec![
        (
            Name::from("d_t"),
            Constraint::new(p("MonadTrans"), vec![var("t")]),
        ),
        (
            Name::from("d_m"),
            Constraint::new(p("Monad"), vec![var("m")]),
        ),
    ];

    // Linear chain of 64 layers succeeds within MAX_ENTAIL_DEPTH=64; 65 layers hits DepthLimit.
    let mut linear64 = var("t");
    for _ in 1..64 {
        linear64 = compose(var("t"), linear64);
    }
    assert!(
        entail(
            &d,
            &givens,
            &Constraint::new(p("MonadTrans"), vec![linear64])
        )
        .is_ok(),
        "linear ComposeT chain of 64 layers must succeed within MAX_ENTAIL_DEPTH=64"
    );

    let mut linear65 = var("t");
    for _ in 1..65 {
        linear65 = compose(var("t"), linear65);
    }
    let lin_err = entail(
        &d,
        &givens,
        &Constraint::new(p("MonadTrans"), vec![linear65]),
    )
    .expect_err("linear ComposeT chain of 65 layers must hit DepthLimit");
    assert!(
        matches!(lin_err, ElabError::DepthLimit(_)),
        "expected ElabError::DepthLimit for linear ComposeT depth=65, got {lin_err:?}"
    );

    let mut balanced64 = var("t");
    for _ in 0..6 {
        balanced64 = compose(balanced64.clone(), balanced64);
    }
    let bal_term = entail(
        &d,
        &givens,
        &Constraint::new(p("MonadTrans"), vec![balanced64.clone()]),
    )
    .expect("balanced 64-layer ComposeT tree (depth 7) must elaborate cleanly");
    let bal_wrapped = Term::lam("d_t", Term::lam("d_m", bal_term));
    let bal_scheme = Scheme::new(
        vec![(Name::from("t"), k_t), (Name::from("m"), k_f)],
        Type::fun(
            dict("MonadTrans", vec![var("t")]),
            Stage::Pure,
            Type::fun(
                dict("Monad", vec![var("m")]),
                Stage::Pure,
                dict("MonadTrans", vec![balanced64]),
            ),
        ),
    );
    Checker::new(&d)
        .check_top(&bal_wrapped, &bal_scheme)
        .expect("balanced 64-layer ComposeT dictionary must type-check");
}

#[test]
fn model_rejects_invalid_compose_t_and_overlap_agreeing_with_compiler() {
    let (d, _, _) = compose_t_decls();
    let int = Type::con("Prelude", "Int");
    let reader_int = Type::app(Type::con("M", "ReaderT"), int);
    let bad_t = Type::con("M", "BadT");
    let id_m = Type::con("M", "Identity");
    let no_monad = Type::con("M", "NoMonad");

    // 1. Missing transformed Monad on BadT cannot be hidden behind ComposeT (either side).
    for tr in [
        compose(bad_t.clone(), reader_int.clone()),
        compose(reader_int.clone(), bad_t),
    ] {
        let err = entail(&d, &[], &Constraint::new(p("MonadTrans"), vec![tr.clone()]))
            .expect_err("ComposeT over BadT must fail MonadTrans");
        assert!(matches!(err, ElabError::NoInstance(_)), "got {err:?}");

        let err_m = entail(
            &d,
            &[],
            &Constraint::new(p("Monad"), vec![Type::app(tr, id_m.clone())]),
        )
        .expect_err("ComposeT over BadT must fail Monad");
        assert!(matches!(err_m, ElabError::NoInstance(_)), "got {err_m:?}");
    }

    // 2. Missing base Monad on NoMonad fails behind ComposeT.
    let valid_tr = compose(reader_int.clone(), reader_int);
    let err_base = entail(
        &d,
        &[],
        &Constraint::new(p("Monad"), vec![Type::app(valid_tr, no_monad)]),
    )
    .expect_err("ComposeT over non-Monad base must fail");
    assert!(
        matches!(err_base, ElabError::NoInstance(_)),
        "got {err_base:?}"
    );

    // 3. Strict overlap: quantified given `MonadTrans (ComposeT t u)` overlaps global
    //    `instance Monad (ComposeT t u m)` -> `ElabError::Ambiguous` (mirrors FLICK-C003).
    let comp_tu = compose(var("t"), var("u"));
    let overlap_givens = vec![
        (
            Name::from("d_comp"),
            Constraint::new(p("MonadTrans"), vec![comp_tu.clone()]),
        ),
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
    let err_overlap = entail(
        &d,
        &overlap_givens,
        &Constraint::new(p("Monad"), vec![Type::app(comp_tu, var("m"))]),
    )
    .expect_err("quantified given MonadTrans (ComposeT t u) overlapping global Monad (ComposeT t u m) must be Ambiguous");
    assert!(
        matches!(err_overlap, ElabError::Ambiguous(_, ref cs) if cs.len() == 2),
        "expected Ambiguous(2), got {err_overlap:?}"
    );
}

const COMPOSE_PROGRAM_SRC: &str = r#"
module Main exposing (left_ok, right_ok, left_err, right_err, repeated_ok)

class (forall m. Monad m => Monad (t m)) => MonadTrans (t : (Type -> Type) -> Type -> Type) =
  lift : forall c m a. Monad m => (m a)^c -> (t m a)^c

type ComposeT
  (t : (Type -> Type) -> Type -> Type)
  (u : (Type -> Type) -> Type -> Type)
  (m : Type -> Type)
  a = ComposeT (t (u m) a)

run_compose : (ComposeT t u m a)^c -> (t (u m) a)^c
let run_compose (ComposeT action) = action

instance (MonadTrans t, MonadTrans u, Monad m) => Functor (ComposeT t u m) =
  let map f (ComposeT action) = ComposeT (map f action)

instance (MonadTrans t, MonadTrans u, Monad m) => Applicative (ComposeT t u m) =
  let pure x = ComposeT (pure x)
  let map2 f (ComposeT l) (ComposeT r) = ComposeT (map2 f l r)

instance (MonadTrans t, MonadTrans u, Monad m) => Monad (ComposeT t u m) =
  let flat_map f (ComposeT action) = ComposeT (flat_map (fun a -> run_compose (f a)) action)

instance (MonadTrans t, MonadTrans u) => MonadTrans (ComposeT t u) =
  let lift action = ComposeT (lift (lift action))

type Identity a = Identity a

run_id : (Identity a)^c -> a^c
let run_id (Identity x) = x

instance Functor Identity =
  let map f (Identity x) = Identity (f x)

instance Applicative Identity =
  let pure x = Identity x
  let map2 f (Identity a) (Identity b) = Identity (f a b)

instance Monad Identity =
  let flat_map f (Identity x) = f x

type ReaderT r (m : Type -> Type) a = ReaderT (r -> m a)

run_reader : (ReaderT r m a)^c -> r^d -> (m a)^(c + d)
let run_reader (ReaderT f) r = f r

instance Functor m => Functor (ReaderT r m) =
  let map f (ReaderT g) = ReaderT (fun r -> map f (g r))

instance Applicative m => Applicative (ReaderT r m) =
  let pure x = ReaderT (fun _ -> pure x)
  let map2 f l r = ReaderT (fun env -> map2 f (run_reader l env) (run_reader r env))

instance Monad m => Monad (ReaderT r m) =
  let flat_map f action = ReaderT (fun env -> flat_map (fun a -> run_reader (f a) env) (run_reader action env))

instance MonadTrans (ReaderT r) =
  let lift ma = ReaderT (fun _ -> ma)

type ExceptT e (m : Type -> Type) a = ExceptT (m (Result e a))

run_except : (ExceptT e m a)^c -> (m (Result e a))^c
let run_except (ExceptT ma) = ma

instance Functor m => Functor (ExceptT e m) =
  let map f (ExceptT ma) = ExceptT (map (Result.map f) ma)

instance Monad m => Applicative (ExceptT e m) =
  let pure x = ExceptT (pure (Ok x))
  let map2 f l r =
    ExceptT (do {
      a <- run_except l
      match a with
      | Err e -> pure (Err e)
      | Ok x -> do {
        b <- run_except r
        match b with
        | Err e -> pure (Err e)
        | Ok y -> pure (Ok (f x y))
      }
    })

instance Monad m => Monad (ExceptT e m) =
  let flat_map f action =
    ExceptT (do {
      r <- run_except action
      match r with
      | Err e -> pure (Err e)
      | Ok x -> run_except (f x)
    })

instance MonadTrans (ExceptT e) =
  let lift ma = ExceptT (map Ok ma)

type StateT s (m : Type -> Type) a = StateT (s -> m (a, s))

run_state : (StateT s m a)^c -> s^d -> (m (a, s))^(c + d)
let run_state (StateT step) s = step s

instance Functor m => Functor (StateT s m) =
  let map f (StateT step) = StateT (fun s -> map (fun (a, s1) -> (f a, s1)) (step s))

instance Monad m => Applicative (StateT s m) =
  let pure x = StateT (fun s -> pure (x, s))
  let map2 f l r =
    StateT (fun s -> do {
      (a, s1) <- run_state l s
      (b, s2) <- run_state r s1
      pure (f a b, s2)
    })

instance Monad m => Monad (StateT s m) =
  let flat_map f action =
    StateT (fun s -> do {
      (a, s1) <- run_state action s
      run_state (f a) s1
    })

instance MonadTrans (StateT s) =
  let lift ma = StateT (fun s -> do { a <- ma; pure (a, s) })

via_trans : (MonadTrans tr, Monad m) => Int -> (m Int)^c -> (tr m Int)^c
let via_trans fee base = map (+ 1) (do {
  x <- lift base
  pure (x + fee)
})

left_ok : Result String (Int, Int)
let left_ok =
  action : ComposeT (ComposeT (ReaderT String) (StateT Int)) (ExceptT String) Identity Int
  let action = via_trans 200 (pure 2500)
  run_id (run_except (run_state (run_reader (run_compose (run_compose action)) "us") 10))

right_ok : Result String (Int, Int)
let right_ok =
  action : ComposeT (ReaderT String) (ComposeT (StateT Int) (ExceptT String)) Identity Int
  let action = via_trans 200 (pure 2500)
  run_id (run_except (run_state (run_compose (run_reader (run_compose action) "us")) 10))

left_err : Result String (Int, Int)
let left_err =
  fail : ComposeT (ComposeT (ReaderT String) (StateT Int)) (ExceptT String) Identity Int
  let fail = ComposeT (ComposeT (ReaderT (fun _ -> StateT (fun _ -> ExceptT (Identity (Err "boom"))))))
  let action = flat_map (fun x -> pure (x + 1)) fail
  run_id (run_except (run_state (run_reader (run_compose (run_compose action)) "us") 10))

right_err : Result String (Int, Int)
let right_err =
  fail : ComposeT (ReaderT String) (ComposeT (StateT Int) (ExceptT String)) Identity Int
  let fail = ComposeT (ReaderT (fun _ -> ComposeT (StateT (fun _ -> ExceptT (Identity (Err "boom"))))))
  let action = flat_map (fun x -> pure (x + 1)) fail
  run_id (run_except (run_state (run_compose (run_reader (run_compose action) "us")) 10))

repeated_ok : Int
let repeated_ok =
  action : ComposeT (ComposeT (ReaderT String) (ReaderT Int)) (ReaderT Bool) Identity Int
  let action = via_trans 200 (pure 2500)
  run_id (run_reader (run_reader (run_reader (run_compose (run_compose action)) "us") 1) true)
"#;

#[test]
fn cross_check_flick_core_and_model_typecheck_composed_transformers_program() {
    let modules = run::compile_source(COMPOSE_PROGRAM_SRC)
        .unwrap_or_else(|e| panic!("flick-core must compile composed transformers program: {e}"));
    let prog = run::program(&modules);
    let model_errs = run::check(&modules, &prog);
    assert!(
        model_errs.is_empty(),
        "flick-model λFlick⁺ checker must accept translated ComposeT program: {model_errs:?}"
    );
}
