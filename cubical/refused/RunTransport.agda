{-# OPTIONS --erased-cubical --erasure #-}
-- refused: [DefinitionIsErased] Identifier transport is declared erased
-- A transport along `ua` is no code of a program.
module RunTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool

negate : Bool → Bool
negate = transport (ua notEquiv)
