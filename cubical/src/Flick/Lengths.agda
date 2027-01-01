-- A vector at two lengths that are equal. What computes after a transport
-- depends on how the vector is written down.
module Flick.Lengths where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool hiding (_≤_)
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Vec

-- As in `tests/check/pass/types/vec_replicate.fl`.

copies : {A : Type} (n : ℕ) → A → Vec A n
copies zero x = []
copies (suc n) x = x ∷ copies n x

pair : Vec Bool 2
pair = true ∷ false ∷ []

-- Lengths that are equal by computing: nothing is moved.

computed : Vec Bool (1 + 1)
computed = pair

-- Lengths that are equal by a lemma. Both are known numbers, and still
-- `refused/StuckHead.agda` cannot compute the `head` of this vector: a function
-- that needs `suc` of the length does not compute on a transported vector.

moved : Vec Bool 2
moved = subst (Vec Bool) (+-comm 1 1) pair

nothing : Vec Bool (0 + 0)
nothing = subst (Vec Bool) (+-comm 0 0) []

-- A function of every length does compute.

first-or : {n : ℕ} → Bool → Vec Bool n → Bool
first-or other [] = other
first-or other (x ∷ _) = x

moved-first : first-or false moved ≡ true
moved-first = refl

nothing-first : first-or false nothing ≡ false
nothing-first = refl

-- A lemma says it for `head` and for every length.

moved-head : {n m : ℕ} (e : n ≡ m) (x : Bool) (xs : Vec Bool n) →
  head (subst (Vec Bool) (cong suc e) (x ∷ xs)) ≡ x
moved-head {n} e x xs =
  J (λ m e → head (subst (Vec Bool) (cong suc e) (x ∷ xs)) ≡ x)
    (cong head (transportRefl (x ∷ xs))) e

-- The same vector as pairs, where the length is a number and no index. All of
-- it computes at known lengths.

Tuple : Type → ℕ → Type
Tuple A zero = Unit
Tuple A (suc n) = A × Tuple A n

moved-tuple : subst (Tuple Bool) (+-comm 1 1) (true , false , tt) ≡ (true , false , tt)
moved-tuple = refl

-- What an erased program does: it keeps the elements and drops the lengths.
-- That is right for a length, because every proof of `n ≡ n` is `refl`.

elements : {n : ℕ} → Vec Bool n → Tuple Bool n
elements [] = tt
elements (x ∷ xs) = x , elements xs

only-one : (n : ℕ) (e : n ≡ n) → e ≡ refl
only-one n e = isSetℕ n n e refl

nothing-moves : {n : ℕ} (e : n ≡ n) (xs : Vec Bool n) → subst (Vec Bool) e xs ≡ xs
nothing-moves e xs =
  cong (λ r → subst (Vec Bool) r xs) (only-one _ e) ∙ transportRefl xs
