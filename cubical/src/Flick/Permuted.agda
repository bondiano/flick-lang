-- `Same` of `Flick.Bags` counts letters. Here it is shown to be what one
-- expects: one list is the other with its neighbours exchanged some times.
module Flick.Permuted where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Flick.Bags

data Permuted : List Letter → List Letter → Type where
  stay : {xs : List Letter} → Permuted xs xs
  keep : (x : Letter) {xs ys : List Letter} → Permuted xs ys → Permuted (x ∷ xs) (x ∷ ys)
  swap : (x y : Letter) (xs : List Letter) → Permuted (x ∷ y ∷ xs) (y ∷ x ∷ xs)
  then : {xs ys zs : List Letter} → Permuted xs ys → Permuted ys zs → Permuted xs zs

back : {xs ys : List Letter} → Permuted xs ys → Permuted ys xs
back stay = stay
back (keep x p) = keep x (back p)
back (swap x y xs) = swap y x xs
back (then p q) = then (back q) (back p)

add-add : (x y : Letter) (v : Counts) → add x (add y v) ≡ add y (add x v)
add-add a a v = refl
add-add a b v = refl
add-add a c v = refl
add-add b a v = refl
add-add b b v = refl
add-add b c v = refl
add-add c a v = refl
add-add c b v = refl
add-add c c v = refl

to-same : {xs ys : List Letter} → Permuted xs ys → Same xs ys
to-same stay = refl
to-same (keep x p) = cong (add x) (to-same p)
to-same (swap x y xs) = add-add x y (tally xs)
to-same (then p q) = to-same p ∙ to-same q

-- A letter goes past any number of another one.

past : (x y : Letter) (n : ℕ) (xs : List Letter) → Permuted (x ∷ many y n xs) (many y n (x ∷ xs))
past x y zero xs = stay
past x y (suc n) xs = then (swap x y (many y n xs)) (keep y (past x y n xs))

under : (y : Letter) (n : ℕ) {xs ys : List Letter} → Permuted xs ys → Permuted (many y n xs) (many y n ys)
under y zero p = p
under y (suc n) p = keep y (under y n p)

insert-sorted : (x : Letter) (v : Counts) → Permuted (x ∷ sorted v) (sorted (add x v))
insert-sorted a v = stay
insert-sorted b (x , y , z) = past b a x _
insert-sorted c (x , y , z) = then (past c a x _) (under a x (past c b y _))

sort : (xs : List Letter) → Permuted xs (sorted (tally xs))
sort [] = stay
sort (x ∷ xs) = then (keep x (sort xs)) (insert-sorted x (tally xs))

from-same : {xs ys : List Letter} → Same xs ys → Permuted xs ys
from-same {xs} {ys} e = then (sort xs) (subst (λ v → Permuted (sorted v) ys) (sym e) (back (sort ys)))
