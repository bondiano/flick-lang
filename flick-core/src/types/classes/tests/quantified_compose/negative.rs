//! Negative coherence, missing evidence, cycle, and Paterson tests proving
//! invalid stacks cannot hide behind `ComposeT`.

use super::{CLASSES_MOD, COMPOSE_MOD, TRANSFORMERS_MOD, error_codes};
use crate::types::codes;

#[test]
fn negative_missing_evidence_and_overlap_cannot_hide_behind_compose_t() {
    // 1. BadT lacks Monad (BadT m), so ComposeT BadT (ReaderT String) cannot resolve Monad/MonadTrans.
    let bad_inner = r"
module Trans.BadCompose exposing (bad_left, bad_right, bad_base, bad_monoid)

import Trans.Classes exposing (MonadTrans(..))
import Trans.ComposeT exposing (ComposeT(..))
import Trans.Stack exposing (Identity(..), ReaderT(..), ExceptT(..), WriterT(..))

type BadT (m : Type -> Type) a = BadT (m a)
type NoMonad a = NoMonad a
type NoMonoid = NoMonoid Int

use_trans : (MonadTrans tr, Monad m) => m Int -> tr m Int
let use_trans ma = do {
  x <- lift ma
  pure (x + 1)
}

bad_left : ComposeT BadT (ReaderT String) Identity Int
let bad_left = use_trans (Identity 1)

bad_right : ComposeT (ReaderT String) BadT Identity Int
let bad_right = use_trans (Identity 1)

bad_base : ComposeT (ReaderT String) (ExceptT String) NoMonad Int
let bad_base = use_trans (NoMonad 1)

bad_monoid : ComposeT (WriterT NoMonoid) (ReaderT String) Identity Int
let bad_monoid = use_trans (Identity 1)
";
    let errs = error_codes(&[
        ("Trans.Classes", CLASSES_MOD),
        ("Trans.ComposeT", COMPOSE_MOD),
        ("Trans.Stack", TRANSFORMERS_MOD),
        ("Trans.BadCompose", bad_inner),
    ]);
    let c001_count = errs.iter().filter(|(c, _)| *c == codes::C001).count();
    assert!(
        c001_count >= 4,
        "all four invalid ComposeT instantiations must fail with FLICK-C001: {errs:?}"
    );
    assert!(errs.iter().any(|(_, m)| m.contains("MonadTrans BadT")));
    assert!(errs.iter().any(|(_, m)| m.contains("Monad NoMonad")));
    assert!(errs.iter().any(|(_, m)| m.contains("Monoid NoMonoid")));

    // 2. Overlap: assuming concrete `MonadTrans (ComposeT t u)` alongside the global
    //    `Monad (ComposeT t u m)` instance must fail with strict coherence `FLICK-C003`.
    let overlap_given = r"
module Trans.ComposeOverlap exposing (bad)

import Trans.Classes exposing (MonadTrans(..))
import Trans.ComposeT exposing (ComposeT(..))

bad : (MonadTrans (ComposeT t u), MonadTrans t, MonadTrans u, Monad m) => m Int -> ComposeT t u m Int
let bad ma = do {
  x <- lift ma
  pure (x + 1)
}
";
    let errs = error_codes(&[
        ("Trans.Classes", CLASSES_MOD),
        ("Trans.ComposeT", COMPOSE_MOD),
        ("Trans.ComposeOverlap", overlap_given),
    ]);
    assert!(
        errs.iter().any(|(c, _)| *c == codes::C003),
        "quantified given MonadTrans (ComposeT t u) overlapping global Monad (ComposeT t u m) must emit C003: {errs:?}"
    );
}

#[test]
fn negative_superclass_cycles_and_paterson_rejected_with_compose_t() {
    // 1. Direct self-cycle via instance context: `MonadTrans SelfLoopT` cannot discharge
    //    its own quantified superclass `Monad (SelfLoopT m)` through itself (`FLICK-C001`).
    let self_cycle = r"
module Trans.ComposeSelfCycle exposing (SelfLoopT(..))

import Trans.Classes exposing (MonadTrans(..))

type SelfLoopT (m : Type -> Type) a = SelfLoopT (m a)

instance (MonadTrans SelfLoopT, Monad m) => Functor (SelfLoopT m) =
  let map f (SelfLoopT ma) = SelfLoopT (map f ma)

instance (MonadTrans SelfLoopT, Monad m) => Applicative (SelfLoopT m) =
  let pure x = SelfLoopT (pure x)
  let map2 f (SelfLoopT a) (SelfLoopT b) = SelfLoopT (map2 f a b)

instance (MonadTrans SelfLoopT, Monad m) => Monad (SelfLoopT m) =
  let flat_map f (SelfLoopT ma) = SelfLoopT (flat_map (fun a -> match f a with | SelfLoopT mb -> mb) ma)

instance MonadTrans SelfLoopT =
  let lift ma = SelfLoopT ma
";
    let errs = error_codes(&[
        ("Trans.Classes", CLASSES_MOD),
        ("Trans.ComposeSelfCycle", self_cycle),
    ]);
    assert!(
        errs.iter().any(|(c, _)| *c == codes::C001),
        "self-cyclic transformer trying to discharge its own MonadTrans superclass must fail with C001: {errs:?}"
    );

    // 2. Mutual instance superclass cycle between CycleA and CycleB: rejected with C008.
    let mutual_cycle = r"
module Trans.ComposeMutualCycle exposing (CycleA(..), CycleB(..))

import Trans.Classes exposing (MonadTrans(..))

type CycleA (m : Type -> Type) a = CycleA (m a)
type CycleB (m : Type -> Type) a = CycleB (m a)

instance (MonadTrans CycleB, Monad m) => Functor (CycleA m) =
  let map f (CycleA ma) = CycleA (map f ma)

instance (MonadTrans CycleB, Monad m) => Applicative (CycleA m) =
  let pure x = CycleA (pure x)
  let map2 f (CycleA a) (CycleA b) = CycleA (map2 f a b)

instance (MonadTrans CycleB, Monad m) => Monad (CycleA m) =
  let flat_map f (CycleA ma) = CycleA (flat_map (fun a -> match f a with | CycleA mb -> mb) ma)

instance MonadTrans CycleA =
  let lift ma = CycleA ma

instance (MonadTrans CycleA, Monad m) => Functor (CycleB m) =
  let map f (CycleB ma) = CycleB (map f ma)

instance (MonadTrans CycleA, Monad m) => Applicative (CycleB m) =
  let pure x = CycleB (pure x)
  let map2 f (CycleB a) (CycleB b) = CycleB (map2 f a b)

instance (MonadTrans CycleA, Monad m) => Monad (CycleB m) =
  let flat_map f (CycleB ma) = CycleB (flat_map (fun a -> match f a with | CycleB mb -> mb) ma)

instance MonadTrans CycleB =
  let lift ma = CycleB ma
";
    let errs = error_codes(&[
        ("Trans.Classes", CLASSES_MOD),
        ("Trans.ComposeMutualCycle", mutual_cycle),
    ]);
    assert!(
        errs.iter().any(|(c, _)| *c == codes::C008),
        "mutual MonadTrans superclass cycle must fail with C008: {errs:?}"
    );

    // 3. Attempting to hide a cycle via ComposeT in an instance context violates Paterson (C007).
    let compose_cycle_paterson = r"
module Trans.ComposePatersonCycle exposing (BadWrap(..))

import Trans.Classes exposing (MonadTrans(..))
import Trans.ComposeT exposing (ComposeT(..))

type BadWrap (m : Type -> Type) a = BadWrap (m a)

instance (MonadTrans (ComposeT BadWrap BadWrap), Monad m) => Functor (BadWrap m) =
  let map f (BadWrap ma) = BadWrap (map f ma)
";
    let errs = error_codes(&[
        ("Trans.Classes", CLASSES_MOD),
        ("Trans.ComposeT", COMPOSE_MOD),
        ("Trans.ComposePatersonCycle", compose_cycle_paterson),
    ]);
    assert!(
        errs.iter().any(|(c, _)| *c == codes::C007),
        "non-shrinking ComposeT context on an instance must fail Paterson C007: {errs:?}"
    );
}
