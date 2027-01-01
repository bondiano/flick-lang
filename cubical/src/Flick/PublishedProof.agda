-- The proof for `Flick.Published`. The rows are those of `named` by computing;
-- the rest is what `Flick.UploadLaws` moved to the numbers.
module Flick.PublishedProof where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool
open import Cubical.Data.List
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Flick.Protocol
open import Flick.Published
open import Flick.Upload
open import Flick.UploadLaws

by-names : Row → Row
by-names r = row (from r) (input r) (named-step (from r) (input r))

-- All rows at once

same-rows : rows ≡ map by-names rows
same-rows = refl

each : {P : Row → Type} → ((r : Row) → outcome r ≡ named-step (from r) (input r) → P r) →
  (rs : List Row) → rs ≡ map by-names rs → Every P rs
each f [] e = tt
each f (r ∷ rs) e = f r (cong first e) , each f rs (cong rest e)
  where
  first : List Row → Decision (Phase × Bytes) Command Reason
  first [] = outcome r
  first (x ∷ _) = outcome x
  rest : List Row → List Row
  rest [] = []
  rest (_ ∷ xs) = xs

follows : Follows coded
at follows = to-code
starts follows = refl
answers follows = each (λ r e → cong (onto to-code) e ∙ same-step (from r) (input r)) rows same-rows
shows follows = each (λ r _ → same-view (from r)) rows same-rows

proof : Statement
proof =
  follows , end-refuses-coded ,
  λ s t i sent e other → bytes-stay-coded s t i sent e (same-input i ∙ other)
  where
  same-input : (i : Input) → appends i ≡ appended i
  same-input (append _) = refl
  same-input seal = refl
  same-input publish = refl
  same-input confirmed = refl
  same-input failed = refl
  same-input unknown = refl
  same-input found-published = refl
  same-input found-absent = refl
