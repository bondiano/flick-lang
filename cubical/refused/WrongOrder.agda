-- refused: [UnequalTerms] notified != saved of type Command
-- A flat table that sends what `Close` raises newest first.
module WrongOrder where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool
open import Flick.Chart
open import Flick.ChartLimits

same-turn-as : step newest-first dirty (close false) ≡ step chart dirty (close false)
same-turn-as = refl
