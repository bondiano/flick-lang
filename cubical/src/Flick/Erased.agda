{-# OPTIONS --erased-cubical --erasure #-}
-- What may be erased: the path may, the function that it stands for may not.
module Flick.Erased where

open import Agda.Builtin.Bool public
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (notEquiv)

-- The code of a conversion, and a proof that it is the transport along a path.
-- Only the code is there when the program runs.

record Conversion (A B : Type) : Type₁ where
  field
    to : A → B
    @0 path : A ≡ B
    @0 agrees : (x : A) → transport path x ≡ to x

open Conversion public

-- Nothing of a module in full Cubical Agda is code here, `not` of the library
-- neither.

flip : Bool → Bool
flip false = true
flip true = false

negate : Conversion Bool Bool
to negate = flip
path negate = ua notEquiv
agrees negate false = refl
agrees negate true = refl
