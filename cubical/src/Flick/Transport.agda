-- What a transport does to a value of `Bool`.
module Flick.Transport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool
open import Cubical.Relation.Nullary

-- Two paths with the same ends.

p q : Bool ≡ Bool
p = ua (idEquiv Bool)
q = ua notEquiv

-- Each of these holds by computing. `refl` has no other way to hold.

along-p : transport p true ≡ true
along-p = refl

along-q : transport q true ≡ false
along-q = refl

-- The control: the function itself.

directly : not true ≡ false
directly = refl

-- A lemma says it for every equivalence and every value. It is a proof, and
-- computes nothing of an unknown `e`.

by-lemma : {A B : Type} (e : A ≃ B) (x : A) → transport (ua e) x ≡ equivFun e x
by-lemma = uaβ

-- So the two paths differ, and no proof makes them one.

differ : ¬ p ≡ q
differ same = true≢false (cong (λ r → transport r true) same)

-- A program that forgets the path and keeps the value gives the wrong answer
-- for `q`, though both ends are `Bool`.

forget : Bool ≡ Bool → Bool → Bool
forget _ x = x

forgets-p : (x : Bool) → forget p x ≡ transport p x
forgets-p false = refl
forgets-p true = refl

forget-is-wrong : ¬ ((r : Bool ≡ Bool) (x : Bool) → forget r x ≡ transport r x)
forget-is-wrong same = true≢false (same q true)

-- A path over a family that changes, and composition.

over : PathP (λ i → q i) true false
over = toPathP refl

one-after-another : {A B C : Type} (r : A ≡ B) (s : B ≡ C) (x : A) →
  transport (r ∙ s) x ≡ transport s (transport r x)
one-after-another = transportComposite

twice : transport (q ∙ q) true ≡ true
twice = refl
