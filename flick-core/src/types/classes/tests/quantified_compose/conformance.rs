//! Cross-module `ComposeT` conformance tests covering both parenthesizations,
//! repeated transformer constructors, `WriterT` under `Monoid`, depth-4 stacks,
//! and `Eff` capture-preserving composition.

use super::{
    CLASSES_MOD, COMPOSE_MOD, Dict, Limits, TRANSFORMERS_MOD, check_all_with_limits, errors_only,
};

const COMBINATORS_MOD: &str = r"
module Trans.Combinators exposing (
  via_monad_trans,
  via_applicative,
  via_functor,
  compose_left_three,
  compose_right_three,
  compose_four,
  compose_captured,
)

import Trans.Classes exposing (MonadTrans(..))
import Trans.ComposeT exposing (ComposeT(..))

// Exercises Monad, Applicative, and Functor solely through MonadTrans's quantified superclass.
via_monad_trans : (MonadTrans tr, Monad m) => Int -> (m Int)^c -> (tr m Int)^c
let via_monad_trans fee base = do {
  x <- lift base
  pure (x + fee)
}

via_applicative : (MonadTrans tr, Monad m) => (m Int)^c -> (m Int)^c -> (tr m Int)^c
let via_applicative a b = map2 (+) (lift a) (lift b)

via_functor : (MonadTrans tr, Monad m) => Int -> (m Int)^c -> (tr m Int)^c
let via_functor fee base = map (+ fee) (lift base)

// Left-associated triple: ComposeT (ComposeT t u) v — zero intermediate Monad constraints.
compose_left_three :
  (MonadTrans t, MonadTrans u, MonadTrans v, Monad m) =>
  Int -> (m Int)^c -> (ComposeT (ComposeT t u) v m Int)^c
let compose_left_three fee base = via_monad_trans fee base

// Right-associated triple: ComposeT t (ComposeT u v) — zero intermediate Monad constraints.
compose_right_three :
  (MonadTrans t, MonadTrans u, MonadTrans v, Monad m) =>
  Int -> (m Int)^c -> (ComposeT t (ComposeT u v) m Int)^c
let compose_right_three fee base = via_monad_trans fee base

// Depth-4 balanced composition: ComposeT (ComposeT t1 t2) (ComposeT t3 t4).
compose_four :
  (MonadTrans t1, MonadTrans t2, MonadTrans t3, MonadTrans t4, Monad m) =>
  Int -> (m Int)^c -> (ComposeT (ComposeT t1 t2) (ComposeT t3 t4) m Int)^c
let compose_four fee base = do {
  a <- via_functor fee base
  b <- via_applicative (pure 10) (pure 5)
  pure (a + b)
}

// Capture-preserving composition across a user callback capturing `c`.
compose_captured :
  (MonadTrans t, MonadTrans u, Monad m) =>
  (Int -> Int)^c -> (m Int)^d -> (ComposeT t u m Int)^(c + d)
let compose_captured adjust base = do {
  subtotal <- lift base
  pure (adjust subtotal)
}
";

const CONSUMER_MOD: &str = r#"
module Trans.Consumer exposing (
  use_left_stack,
  use_right_stack,
  use_repeated_readers,
  use_four_layer,
  use_eff_base,
)

import Trans.Classes exposing (MonadTrans(..))
import Trans.ComposeT as ComposeT exposing (ComposeT(..))
import Trans.Stack as Stack exposing (
  Identity(..),
  ReaderT(..),
  ExceptT(..),
  WriterT(..),
  StateT(..),
  run_id,
  run_reader,
  run_except,
  run_writer,
  run_state,
)
import Trans.Combinators exposing (
  via_monad_trans,
  via_applicative,
  via_functor,
  compose_left_three,
  compose_right_three,
  compose_four,
  compose_captured,
)

use_left_stack : Result String (Int, List String)
let use_left_stack =
  action : ComposeT (ComposeT (ReaderT String) (WriterT (List String))) (ExceptT String) Identity Int
  let action = compose_left_three 200 (pure 2500)
  run_id (run_except (run_writer (run_reader (ComposeT.run (ComposeT.run action)) "us")))

use_right_stack : Result String (Int, List String)
let use_right_stack =
  action : ComposeT (ReaderT String) (ComposeT (WriterT (List String)) (ExceptT String)) Identity Int
  let action = compose_right_three 200 (pure 2500)
  run_id (run_except (run_writer (ComposeT.run (run_reader (ComposeT.run action) "us"))))

use_repeated_readers : Int
let use_repeated_readers =
  action : ComposeT (ComposeT (ReaderT String) (ReaderT Int)) (ReaderT Bool) Identity Int
  let action = compose_left_three 200 (pure 2500)
  let mapped : ComposeT (ReaderT String) (ReaderT Int) Identity Int = via_functor 10 (pure 32)
  let combined : ComposeT (ReaderT String) (ReaderT Int) Identity Int = via_applicative (pure 1) (pure 2)
  let a = run_id (run_reader (run_reader (run_reader (ComposeT.run (ComposeT.run action)) "us") 1) true)
  let b = run_id (run_reader (run_reader (ComposeT.run mapped) "us") 1)
  let c = run_id (run_reader (run_reader (ComposeT.run combined) "us") 1)
  a + b + c

use_four_layer : (Result String (Int, List String), Int)
let use_four_layer =
  action : ComposeT (ComposeT (ReaderT String) (StateT Int)) (ComposeT (WriterT (List String)) (ExceptT String)) Identity Int
  let action = compose_four 200 (pure 2500)
  let inner = run_state (run_reader (ComposeT.run (ComposeT.run action)) "us") 0
  let ((res, final_state)) =
    match run_id (run_except (run_writer (ComposeT.run inner))) with
    | Err e -> (Err e, 0)
    | Ok ((val, st), logs) -> (Ok (val, logs), st)
  (res, final_state)

use_eff_base : Eff none none (Result String Int)
let use_eff_base =
  let base : Eff none none Int = pure 2500
  let action : ComposeT (ReaderT String) (ExceptT String) (Eff none none) Int =
    compose_captured (+ 200) base
  run_except (run_reader (ComposeT.run action) "us")
"#;

#[test]
fn compose_t_cross_module_both_parenthesizations_and_repeated_constructors() {
    // 1. Verify Trans.ComposeT synthesizes Dict::Apply for method bodies and
    //    Dict::Lambda in the quantified `$Monad` superclass slot of `MonadTrans (ComposeT t u)`.
    let compose_res = check_all_with_limits(
        &[
            ("Trans.Classes", CLASSES_MOD),
            ("Trans.ComposeT", COMPOSE_MOD),
        ],
        Limits::default(),
    );
    assert!(
        errors_only(compose_res.diagnostics).is_empty(),
        "Trans.ComposeT must check cleanly"
    );
    assert!(
        compose_res.report.dicts.applies >= 9 && compose_res.report.dicts.supers >= 13,
        "Trans.ComposeT method bodies must elaborate through composed Dict::Apply + Super evidence: {:?}",
        compose_res.report
    );
    let monad_trans_inst = compose_res
        .instances
        .iter()
        .find(|i| i.name == "MonadTrans (ComposeT t u)")
        .expect("MonadTrans (ComposeT t u) instance recorded in typing");
    assert!(
        monad_trans_inst.supers.iter().any(|(slot, dict)| {
            slot == "Monad"
                && matches!(
                    dict,
                    Dict::Lambda { params, body }
                        if params.len() == 1
                            && matches!(
                                body.as_ref(),
                                Dict::Instance { name, args, .. }
                                    if name == "Monad (ComposeT t u m)" && args.len() == 3
                            )
                )
        }),
        "MonadTrans (ComposeT t u) must discharge quantified `$Monad` slot via Dict::Lambda -> Monad (ComposeT t u m): {:?}",
        monad_trans_inst.supers
    );

    // 2. Verify Trans.Combinators resolves all three ordinary superclass interfaces
    //    and composes `MonadTrans (ComposeT t u)` instances.
    let combinator_res = check_all_with_limits(
        &[
            ("Trans.Classes", CLASSES_MOD),
            ("Trans.ComposeT", COMPOSE_MOD),
            ("Trans.Combinators", COMBINATORS_MOD),
        ],
        Limits::default(),
    );
    assert!(
        errors_only(combinator_res.diagnostics).is_empty(),
        "Trans.Combinators must check cleanly"
    );
    assert!(
        combinator_res.report.dicts.applies > 0 && combinator_res.report.dicts.instances > 0,
        "Trans.Combinators must combine Dict::Apply and MonadTrans (ComposeT t u) Dict::Instance: {:?}",
        combinator_res.report
    );

    // 3. Verify Trans.Consumer instantiates both parenthesizations, WriterT+Monoid,
    //    repeated ReaderT constructors, depth-4 balanced stacks, and Eff base across `.iface`.
    let consumer_res = check_all_with_limits(
        &[
            ("Trans.Classes", CLASSES_MOD),
            ("Trans.ComposeT", COMPOSE_MOD),
            ("Trans.Stack", TRANSFORMERS_MOD),
            ("Trans.Combinators", COMBINATORS_MOD),
            ("Trans.Consumer", CONSUMER_MOD),
        ],
        Limits::default(),
    );
    let errors = errors_only(consumer_res.diagnostics);
    assert!(
        errors.is_empty(),
        "expected clean cross-module ComposeT check: {errors:?}"
    );
    assert!(
        consumer_res.dicts.iter().any(
            |d| matches!(d, Dict::Instance { name, .. } if name == "MonadTrans (ComposeT t u)")
        ),
        "expected concrete MonadTrans (ComposeT t u) dictionary in Trans.Consumer: {:?}",
        consumer_res.dicts
    );
}
