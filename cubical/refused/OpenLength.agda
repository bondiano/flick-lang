-- refused: [UnequalTerms] fst (transp (λ i → Tuple Bool (e i)) i0 (x , xs)) != x
-- A length that is not known: also pairs wait for it.
module OpenLength where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Flick.Lengths

stuck : (n m : ℕ) (e : suc n ≡ suc m) (x : Bool) (xs : Tuple Bool n) →
  fst (subst (Tuple Bool) e (x , xs)) ≡ x
stuck n m e x xs = refl
