-- refused: [UnsolvedInteractionMetas]
-- A proof with a hole.
module Hole where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool

wrong : true ≡ false
wrong = {! !}
