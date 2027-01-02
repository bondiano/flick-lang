-- refused: [UnequalTerms] head (Cubical.Data.Vec.Base.transpX-Vec
-- True, and proved as `moved-head` in `Flick.Lengths`. It does not compute:
-- the message has the term that waits, and says nothing of a wrong value.
module StuckHead where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool
open import Cubical.Data.Vec
open import Flick.Lengths

stuck : head moved ≡ true
stuck = refl
