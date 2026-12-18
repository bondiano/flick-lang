//! Quantified dictionary specialization and dynamic-identity tests for Go.

use super::specialize_tests::{build_go_program, find_go_file, fn_block, run_emitted_go};

const QUANTIFIED_STACK_GO_SRC: &str = r"module App.Main exposing (main)

import Host
import Platform

class (forall m. Monad m => Monad (t m)) => QuantTrans (t : (Type -> Type) -> Type -> Type) =
  quant_lift : forall c m a. Monad m => (m a)^c -> (t m a)^c

type Identity a = Identity a
run_id : Identity a -> a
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
  let map2 f left right = ReaderT (fun r -> map2 f (run_reader left r) (run_reader right r))

instance Monad m => Monad (ReaderT r m) =
  let flat_map f action =
    ReaderT (fun r -> do {
      x <- run_reader action r
      run_reader (f x) r
    })

instance QuantTrans (ReaderT r) =
  let quant_lift ma = ReaderT (fun _ -> ma)

type ExceptT e (m : Type -> Type) a = ExceptT (m (Result e a))
run_except : (ExceptT e m a)^c -> (m (Result e a))^c
let run_except (ExceptT ma) = ma

instance Functor m => Functor (ExceptT e m) =
  let map f (ExceptT ma) =
    ExceptT (map (match _ with | Err e -> Err e | Ok x -> Ok (f x)) ma)

instance Monad m => Applicative (ExceptT e m) =
  let pure x = ExceptT (pure (Ok x))
  let map2 f left right =
    ExceptT
      (do {
        first <- run_except left
        match first with
        | Err e -> pure (Err e)
        | Ok a -> do {
          second <- run_except right
          pure (match second with | Err e -> Err e | Ok b -> Ok (f a b))
        }
      })

instance Monad m => Monad (ExceptT e m) =
  let flat_map f action =
    ExceptT
      (do {
        res <- run_except action
        match res with
        | Err e -> pure (Err e)
        | Ok x -> run_except (f x)
      })

instance QuantTrans (ExceptT e) =
  let quant_lift ma = ExceptT (map Ok ma)

type TallyT (m : Type -> Type) a = TallyT (m (a, Int))
run_tally : (TallyT m a)^c -> (m (a, Int))^c
let run_tally (TallyT ma) = ma

instance Functor m => Functor (TallyT m) =
  let map f (TallyT ma) = TallyT (map (fun (a, n) -> (f a, n)) ma)

instance Applicative m => Applicative (TallyT m) =
  let pure x = TallyT (pure (x, 0))
  let map2 f (TallyT l) (TallyT r) =
    TallyT (map2 (fun (a, n1) (b, n2) -> (f a b, n1 + n2)) l r)

instance Monad m => Monad (TallyT m) =
  let flat_map f (TallyT ma) =
    TallyT
      (do {
        (a, n1) <- ma
        (b, n2) <- run_tally (f a)
        pure (b, n1 + n2)
      })

instance QuantTrans TallyT =
  let quant_lift ma = TallyT (map (_, 1) ma)

type DynStack =
  | (QuantTrans t0, QuantTrans t1) => DynStack (t0 (t1 Identity) Int -> Int) : DynStack

add_shipping : (QuantTrans t0, QuantTrans t1, Monad m) => Int -> (m Int)^c -> (t0 (t1 m) Int)^c
let add_shipping fee action = do {
  subtotal <- quant_lift (quant_lift action)
  pure (subtotal + fee)
}

unwrap_primary : ReaderT Int (ExceptT String Identity) Int -> Int
let unwrap_primary action =
  match run_id (run_except (run_reader action 1)) with
  | Err _ -> 0
  | Ok ok0 -> ok0

unwrap_bias : ReaderT Int (TallyT Identity) Int -> Int
let unwrap_bias action =
  let (inner, cnt) = run_id (run_tally (run_reader action 1))
  inner + cnt

run_static : Int -> Int -> Int
let run_static base fee =
  unwrap_primary (add_shipping fee (pure base))

run_dyn : DynStack -> Int -> Int -> Int
let run_dyn stack base fee =
  match stack with
  | DynStack unwrap -> unwrap (add_shipping fee (pure base))

main : Unit ->{Host.Console; AppError} Unit
let main () =
  Platform.stdout_line (show (run_static 2500 200))
  Platform.stdout_line (show (run_dyn (DynStack unwrap_primary) 2500 200))
  Platform.stdout_line (show (run_dyn (DynStack unwrap_bias) 2500 200))
";

#[test]
fn quantified_transformer_stack_eliminates_inst_super_in_go_while_dynamic_gadt_stays_distinct() {
    let (artifacts, diags) = build_go_program(QUANTIFIED_STACK_GO_SRC, true);
    assert!(diags.is_empty(), "unexpected diagnostics: {diags:#?}");
    let main_go = find_go_file(&artifacts, "m_App_Main.go");

    let static_block = fn_block(main_go, "func F_App_Main__add_shipping_x24_s_");
    let static_header = static_block.lines().next().unwrap_or("");
    assert!(
        !static_header.contains("d0 ")
            && !static_block.contains("flickrt.Inst(")
            && !static_block.contains("flickrt.Super("),
        "static quantified specialization must eliminate runtime dicts and flickrt.Inst/Super:\n{static_block}"
    );

    let dyn_block = fn_block(main_go, "func F_App_Main__add_shipping(");
    assert!(
        dyn_block.contains("flickrt.Inst(") && dyn_block.contains("flickrt.Super("),
        "dynamic GADT fallback must retain runtime Inst/Super dispatch:\n{dyn_block}"
    );

    assert_eq!(run_emitted_go(&artifacts), "2700\n2700\n2701\n");
}

#[test]
fn quantified_canonicalization_nested_instance_method_specializes_cleanly_in_go() {
    let src = include_str!("../../../../tests/run/codegen/quantified_canonicalization.fl");
    let (artifacts, diags) = build_go_program(src, true);
    assert!(diags.is_empty(), "unexpected diagnostics: {diags:#?}");
    let main_go = find_go_file(&artifacts, "m_App_Main.go");
    let nested_block = fn_block(main_go, "func F_App_Main__use_nested_x24_s_");
    assert!(
        !nested_block.contains("flickrt.Inst(") && !nested_block.contains("flickrt.Super("),
        "nested quantified superclass call should specialize statically without Inst/Super:\n{nested_block}"
    );
    assert_eq!(
        run_emitted_go(&artifacts),
        include_str!("../../../../tests/run/codegen/quantified_canonicalization.stdout")
    );
}
