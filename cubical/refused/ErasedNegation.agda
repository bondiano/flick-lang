-- refused: [UnequalTerms] false != true of type Bool
-- The path of `not`, taken for no path at all.
module ErasedNegation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool
open import Flick.Transport

wrong : transport q true ≡ forget q true
wrong = refl
