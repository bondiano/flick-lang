{-# OPTIONS --erased-cubical --erasure #-}
-- refused: [DefinitionIsErased] Identifier path is declared erased
-- The path of a conversion, asked for when the program runs.
module RunPath where

open import Cubical.Foundations.Prelude
open import Flick.Erased

kept : Bool ≡ Bool
kept = path negate
