-- What the quotient of `Flick.Bags` computes, what it cannot tell, and which
-- relations are no ground for one.
module Flick.BagsLimits where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool hiding (_≤_ ; _≟_)
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.List using (List; []; _∷_; length)
open import Cubical.Data.Maybe
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Cubical.HITs.SetQuotients as Quotient
open import Cubical.Relation.Binary.Base
open import Cubical.Relation.Nullary
open import Cubical.Relation.ZigZag.Base
open import Flick.Bags hiding (nothing)

-- Two orders of one bag, with a letter twice. The lists differ, the bags are
-- equal: by the constructor `eq/`, not by computing.

one other : List Letter
one = a ∷ b ∷ a ∷ []
other = b ∷ a ∷ a ∷ []

lists-differ : ¬ one ≡ other
lists-differ e = true≢false (cong starts-with-a e)
  where
  starts-with-a : List Letter → Bool
  starts-with-a (a ∷ _) = true
  starts-with-a _ = false

bags-equal : Path Mixed [ one ] [ other ]
bags-equal = eq/ _ _ refl

-- These compute.

two-of-a : count mixed a (union mixed [ one ] [ c ∷ [] ]) ≡ 2
two-of-a = refl

as-counts : transport (ua counts) [ one ] ≡ (2 , 1 , 0)
as-counts = refl

as-list : transport (sym (ua counts)) (2 , 1 , 0) ≡ [ a ∷ a ∷ b ∷ [] ]
as-list = refl

-- A representation that forgets how many there are: inserting still agrees,
-- counting cannot.

Seen : Type
Seen = Bool × Bool × Bool

seen : List Letter → Seen
seen [] = false , false , false
seen (a ∷ xs) = true , snd (seen xs)
seen (b ∷ xs) = fst (seen xs) , true , snd (snd (seen xs))
seen (c ∷ xs) = fst (seen xs) , fst (snd (seen xs)) , true

no-count-of-seen : ¬ (Σ[ f ∈ (Seen → ℕ) ] ((xs : List Letter) → f (seen xs) ≡ count mixed a [ xs ]))
no-count-of-seen (f , agrees) =
  znots (injSuc (sym (agrees (a ∷ [])) ∙ agrees (a ∷ a ∷ [])))

-- The first letter is no matter of a bag. This is also why a list of commands
-- in their order is none: `commit` before `audit` would be the same bag.

first : List Letter → Maybe Letter
first [] = nothing
first (x ∷ _) = just x

no-first : ¬ (Σ[ f ∈ (Mixed → Maybe Letter) ] ((xs : List Letter) → f [ xs ] ≡ first xs))
no-first (f , agrees) = true≢false (cong is-a (sym (agrees one) ∙ cong f bags-equal ∙ agrees other))
  where
  is-a : Maybe Letter → Bool
  is-a (just a) = true
  is-a _ = false

-- A relation between two representations gives one quotient when each side
-- covers the other and it is closed: `R x y`, `R x′ y` and `R x′ y′` give `R x y′`.

Stands : List Letter → Counts → Type
Stands xs v = tally xs ≡ v

stands : QuasiEquivRel (List Letter) Counts ℓ-zero
fst stands = Stands , λ _ _ → isSetCounts _ _
isQuasiEquivRel.zigzag (snd stands) xy x′y x′y′ = xy ∙ sym x′y ∙ x′y′
isQuasiEquivRel.fwd (snd stands) xs = ∣ tally xs , refl ∣₁
isQuasiEquivRel.bwd (snd stands) v = ∣ sorted v , tally-sorted v ∣₁

-- Not closed: "no longer than". Both sides are covered.

Within : List Letter → ℕ → Type
Within xs n = length xs ≤ n

within-not-closed : ¬ isZigZagComplete Within
within-not-closed closed =
  ¬-<-zero (closed {a = a ∷ []} {b = 1} {a' = []} {b' = 0} ≤-refl (1 , refl) ≤-refl)

-- Not covered: numbers with one more letter, which no list here has.

Wider : List Letter → Counts × ℕ → Type
Wider xs (v , extra) = (tally xs ≡ v) × (extra ≡ 0)

wider-not-covered : ¬ ((w : Counts × ℕ) → Σ[ xs ∈ List Letter ] Wider xs w)
wider-not-covered covers = snotz (snd (snd (covers ((0 , 0 , 0) , 1))))
