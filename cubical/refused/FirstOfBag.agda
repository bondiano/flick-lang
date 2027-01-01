-- refused: [UnequalTerms] a != b of type Letter
-- The first letter of a bag. The quotient asks that lists with the same letters
-- have the same first one; `one` and `other` are such a pair.
module FirstOfBag where

open import Cubical.Foundations.Prelude
open import Flick.Bags
open import Flick.BagsLimits using (one ; other ; first)

alike : Same one other
alike = refl

respects : first one ≡ first other
respects = refl
