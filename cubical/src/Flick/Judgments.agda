-- Flick's own judgments of sameness, each beside what it is in this theory.
-- docs/formal/cubical.md, section 2, has the table.
module Flick.Judgments where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool hiding (_≤_)
open import Cubical.Data.Nat

-- `same_type (Rep Number) Int`: both sides compute to one type. This is the
-- judgment of the checker, and `refl` is all that there is to it.

data Shape : Type where
  number truth : Shape

Rep : Shape → Type
Rep number = ℕ
Rep truth = Bool

same-type : Rep number ≡ ℕ
same-type = refl

-- `TypeEq`, a value that a program may hold, and `cast`.

data TypeEq (A : Type) : Type → Type₁ where
  Refl : TypeEq A A

cast : {A B : Type} → TypeEq A B → A → B
cast Refl x = x

-- From `Refl` the cast is the identity, so Flick may erase it.

cast-refl : {A : Type} (x : A) → cast Refl x ≡ x
cast-refl x = refl

-- Here each path gives a `TypeEq` too, and then it is not the identity. Flick
-- has no such rule: every `TypeEq` comes from `Refl`, at two types that the
-- checker holds for one.

from-path : {A B : Type} → A ≡ B → TypeEq A B
from-path {A} r = subst (TypeEq A) r Refl

cast-moves : cast (from-path (ua notEquiv)) true ≡ false
cast-moves = refl

-- `funext`. In Flick it is a rule of proofs that computes nothing. Here it is
-- a path between functions, and applying it gives back the proofs.

pointwise : {A B : Type} {f g : A → B} → ((x : A) → f x ≡ g x) → f ≡ g
pointwise same i x = same x i

gives-back : {A B : Type} {f g : A → B} (same : (x : A) → f x ≡ g x) (x : A) →
  cong (λ h → h x) (pointwise same) ≡ same x
gives-back same x = refl
