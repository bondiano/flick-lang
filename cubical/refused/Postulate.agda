-- refused: [SafeFlagPostulate]
-- An axiom of one's own.
module Postulate where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool

postulate wrong : true ≡ false
