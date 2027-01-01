-- Where a flat picture of a chart says too little, and four charts that are
-- not `Editor`.
module Flick.ChartLimits where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.List
open import Cubical.Data.Maybe
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary
open import Flick.Protocol
open import Flick.Chart

-- Between two microsteps the leaf is not enough. Here are two states with the
-- same leaf and another future.

waiting quiet : Config
waiting = dirty , save ∷ notify ∷ []
quiet = dirty , []

future : Config → Maybe (Leaf × List Command)
future config = settle 2 config []

same-leaf : fst waiting ≡ fst quiet
same-leaf = refl

sends-something : Maybe (Leaf × List Command) → Bool
sends-something (just (_ , _ ∷ _)) = true
sends-something _ = false

leaf-is-not-enough : ¬ (Σ[ f ∈ (Leaf → Maybe (Leaf × List Command)) ]
  ((config : Config) → f (fst config) ≡ future config))
leaf-is-not-enough (f , agrees) =
  true≢false (cong sends-something (sym (agrees waiting) ∙ agrees quiet))

-- With the queue it is enough: this is the lossless state, and it is not
-- finite before the queue has a limit.

config-is-enough : (config : Config) → future config ≡ settle 2 config []
config-is-enough config = refl

-- A watcher of microsteps sees `dirty` left and entered by `refresh`. A watcher
-- of turns sees the commands, and the same leaf before and after.

Passed : Type
Passed = List (Leaf × Bool)

passes : Leaf → Ask → Passed
passes dirty refresh = (dirty , false) ∷ (dirty , true) ∷ []
passes dirty (close true) = (dirty , false) ∷ (closed , true) ∷ []
passes _ _ = []

leaf-after : Leaf → Ask → Leaf
leaf-after leaf ask = of (turn leaf ask)
  where
  of : Decision Leaf Command Refusal → Leaf
  of (accepted next _) = next
  of (rejected _) = leaf

seems-idle : leaf-after dirty refresh ≡ leaf-after dirty (close false)
seems-idle = refl

was-left : ¬ passes dirty refresh ≡ passes dirty (close false)
was-left e = snotz (cong length e)

-- Four faults of flattening. Each has the leaves of `Editor` and no proof.

faulty : (Leaf → Ask → Decision Leaf Command Refusal → Decision Leaf Command Refusal) → Protocol Leaf
initial (faulty change) = dirty
step (faulty change) leaf ask = change leaf ask (turn leaf ask)
observe (faulty change) leaf = leaf
terminal (faulty change) = ended

same-leaf-as : Leaf → Leaf
same-leaf-as leaf = leaf

Fails : Protocol Leaf → Type
Fails P = ¬ Preserves same-leaf-as chart P

starts-with-stop starts-with-saved is-open : Decision Leaf Command Refusal → Bool
starts-with-stop (accepted _ (stop ∷ _)) = true
starts-with-stop _ = false
starts-with-saved (accepted _ (saved ∷ _)) = true
starts-with-saved _ = false
is-open (accepted dirty _) = true
is-open _ = false

no-exit : Protocol Leaf
no-exit = faulty λ { dirty refresh _ → accepted dirty (flush ∷ start ∷ []) ; _ _ d → d }

no-exit-fails : Fails no-exit
no-exit-fails keeps = true≢false (cong starts-with-stop (on-step keeps dirty refresh))

outer-first : Protocol Leaf
outer-first = faulty λ { dirty (close true) _ → accepted dirty (saved ∷ notified ∷ []) ; _ _ d → d }

outer-first-fails : Fails outer-first
outer-first-fails keeps = false≢true (cong is-open (on-step keeps dirty (close true)))

newest-first : Protocol Leaf
newest-first = faulty λ { dirty (close false) _ → accepted dirty (notified ∷ saved ∷ []) ; _ _ d → d }

newest-first-fails : Fails newest-first
newest-first-fails keeps = true≢false (cong starts-with-saved (on-step keeps dirty (close false)))

half-done : Protocol Leaf
half-done = faulty λ { dirty (close false) _ → accepted dirty (saved ∷ []) ; _ _ d → d }

half-done-fails : Fails half-done
half-done-fails keeps = snotz (injSuc (cong (λ d → length (commands d)) (on-step keeps dirty (close false))))

-- A chart that raises `save` at each `save` never settles. However many rounds
-- it gets, it has no turn, though what it has sent so far is right.

again : ℕ → Config → Maybe Leaf
again _ (leaf , []) = just leaf
again zero (_ , _ ∷ _) = nothing
again (suc n) (leaf , event ∷ rest) = again n (leaf , rest ++ event ∷ [])

never-settles : (n : ℕ) → again n (dirty , save ∷ []) ≡ nothing
never-settles zero = refl
never-settles (suc n) = never-settles n
