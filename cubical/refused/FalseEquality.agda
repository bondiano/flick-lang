-- refused: [UnequalTerms] true != false of type Bool
-- Two values that differ.
module FalseEquality where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool

wrong : true ≡ false
wrong = refl
