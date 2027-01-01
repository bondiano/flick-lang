-- Made by `cubical/bind/bind.mjs --write`. Do not edit.
--
-- The decisions of the machine `Upload` of `Shop.Upload`, digest
-- ba939b1a9b204a1db384a6110098335e9094ebf8f214f7f64a83e8f9c939c296,
-- and what is claimed of an implementation with numbers.
module Flick.Published where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool
open import Cubical.Data.List
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using () renaming (fromℕ to num)
open import Cubical.Data.Unit using (Unit)
open import Flick.Protocol
open import Flick.Upload

record Row : Type where
  constructor row
  field
    from : Phase × Bytes
    input : Input
    outcome : Decision (Phase × Bytes) Command Reason

open Row public

rows : List Row
rows =
  row (writing , num 0) (append (num 0)) (rejected guard-failed) ∷
  row (writing , num 0) (append (num 1)) (accepted (writing , num 1) []) ∷
  row (writing , num 0) (append (num 2)) (accepted (writing , num 2) []) ∷
  row (writing , num 0) (append (num 3)) (accepted (writing , num 3) []) ∷
  row (writing , num 0) (append (num 4)) (accepted (writing , num 4) []) ∷
  row (writing , num 0) (append (num 5)) (rejected guard-failed) ∷
  row (writing , num 0) seal (rejected guard-failed) ∷
  row (writing , num 0) publish (rejected unhandled) ∷
  row (writing , num 0) confirmed (rejected unhandled) ∷
  row (writing , num 0) failed (rejected unhandled) ∷
  row (writing , num 0) unknown (rejected unhandled) ∷
  row (writing , num 0) found-published (rejected unhandled) ∷
  row (writing , num 0) found-absent (rejected unhandled) ∷
  row (writing , num 1) (append (num 0)) (rejected guard-failed) ∷
  row (writing , num 1) (append (num 1)) (accepted (writing , num 2) []) ∷
  row (writing , num 1) (append (num 2)) (accepted (writing , num 3) []) ∷
  row (writing , num 1) (append (num 3)) (accepted (writing , num 4) []) ∷
  row (writing , num 1) (append (num 4)) (rejected guard-failed) ∷
  row (writing , num 1) (append (num 5)) (rejected guard-failed) ∷
  row (writing , num 1) seal (accepted (sealed , num 1) []) ∷
  row (writing , num 1) publish (rejected unhandled) ∷
  row (writing , num 1) confirmed (rejected unhandled) ∷
  row (writing , num 1) failed (rejected unhandled) ∷
  row (writing , num 1) unknown (rejected unhandled) ∷
  row (writing , num 1) found-published (rejected unhandled) ∷
  row (writing , num 1) found-absent (rejected unhandled) ∷
  row (writing , num 2) (append (num 0)) (rejected guard-failed) ∷
  row (writing , num 2) (append (num 1)) (accepted (writing , num 3) []) ∷
  row (writing , num 2) (append (num 2)) (accepted (writing , num 4) []) ∷
  row (writing , num 2) (append (num 3)) (rejected guard-failed) ∷
  row (writing , num 2) (append (num 4)) (rejected guard-failed) ∷
  row (writing , num 2) (append (num 5)) (rejected guard-failed) ∷
  row (writing , num 2) seal (accepted (sealed , num 2) []) ∷
  row (writing , num 2) publish (rejected unhandled) ∷
  row (writing , num 2) confirmed (rejected unhandled) ∷
  row (writing , num 2) failed (rejected unhandled) ∷
  row (writing , num 2) unknown (rejected unhandled) ∷
  row (writing , num 2) found-published (rejected unhandled) ∷
  row (writing , num 2) found-absent (rejected unhandled) ∷
  row (writing , num 3) (append (num 0)) (rejected guard-failed) ∷
  row (writing , num 3) (append (num 1)) (accepted (writing , num 4) []) ∷
  row (writing , num 3) (append (num 2)) (rejected guard-failed) ∷
  row (writing , num 3) (append (num 3)) (rejected guard-failed) ∷
  row (writing , num 3) (append (num 4)) (rejected guard-failed) ∷
  row (writing , num 3) (append (num 5)) (rejected guard-failed) ∷
  row (writing , num 3) seal (accepted (sealed , num 3) []) ∷
  row (writing , num 3) publish (rejected unhandled) ∷
  row (writing , num 3) confirmed (rejected unhandled) ∷
  row (writing , num 3) failed (rejected unhandled) ∷
  row (writing , num 3) unknown (rejected unhandled) ∷
  row (writing , num 3) found-published (rejected unhandled) ∷
  row (writing , num 3) found-absent (rejected unhandled) ∷
  row (writing , num 4) (append (num 0)) (rejected guard-failed) ∷
  row (writing , num 4) (append (num 1)) (rejected guard-failed) ∷
  row (writing , num 4) (append (num 2)) (rejected guard-failed) ∷
  row (writing , num 4) (append (num 3)) (rejected guard-failed) ∷
  row (writing , num 4) (append (num 4)) (rejected guard-failed) ∷
  row (writing , num 4) (append (num 5)) (rejected guard-failed) ∷
  row (writing , num 4) seal (accepted (sealed , num 4) []) ∷
  row (writing , num 4) publish (rejected unhandled) ∷
  row (writing , num 4) confirmed (rejected unhandled) ∷
  row (writing , num 4) failed (rejected unhandled) ∷
  row (writing , num 4) unknown (rejected unhandled) ∷
  row (writing , num 4) found-published (rejected unhandled) ∷
  row (writing , num 4) found-absent (rejected unhandled) ∷
  row (sealed , num 1) (append (num 0)) (rejected unhandled) ∷
  row (sealed , num 1) (append (num 1)) (rejected unhandled) ∷
  row (sealed , num 1) (append (num 2)) (rejected unhandled) ∷
  row (sealed , num 1) (append (num 3)) (rejected unhandled) ∷
  row (sealed , num 1) (append (num 4)) (rejected unhandled) ∷
  row (sealed , num 1) (append (num 5)) (rejected unhandled) ∷
  row (sealed , num 1) seal (rejected unhandled) ∷
  row (sealed , num 1) publish (accepted (publishing , num 1) (audit ∷ commit (num 1) ∷ [])) ∷
  row (sealed , num 1) confirmed (rejected unhandled) ∷
  row (sealed , num 1) failed (rejected unhandled) ∷
  row (sealed , num 1) unknown (rejected unhandled) ∷
  row (sealed , num 1) found-published (rejected unhandled) ∷
  row (sealed , num 1) found-absent (rejected unhandled) ∷
  row (sealed , num 2) (append (num 0)) (rejected unhandled) ∷
  row (sealed , num 2) (append (num 1)) (rejected unhandled) ∷
  row (sealed , num 2) (append (num 2)) (rejected unhandled) ∷
  row (sealed , num 2) (append (num 3)) (rejected unhandled) ∷
  row (sealed , num 2) (append (num 4)) (rejected unhandled) ∷
  row (sealed , num 2) (append (num 5)) (rejected unhandled) ∷
  row (sealed , num 2) seal (rejected unhandled) ∷
  row (sealed , num 2) publish (accepted (publishing , num 2) (audit ∷ commit (num 2) ∷ [])) ∷
  row (sealed , num 2) confirmed (rejected unhandled) ∷
  row (sealed , num 2) failed (rejected unhandled) ∷
  row (sealed , num 2) unknown (rejected unhandled) ∷
  row (sealed , num 2) found-published (rejected unhandled) ∷
  row (sealed , num 2) found-absent (rejected unhandled) ∷
  row (sealed , num 3) (append (num 0)) (rejected unhandled) ∷
  row (sealed , num 3) (append (num 1)) (rejected unhandled) ∷
  row (sealed , num 3) (append (num 2)) (rejected unhandled) ∷
  row (sealed , num 3) (append (num 3)) (rejected unhandled) ∷
  row (sealed , num 3) (append (num 4)) (rejected unhandled) ∷
  row (sealed , num 3) (append (num 5)) (rejected unhandled) ∷
  row (sealed , num 3) seal (rejected unhandled) ∷
  row (sealed , num 3) publish (accepted (publishing , num 3) (audit ∷ commit (num 3) ∷ [])) ∷
  row (sealed , num 3) confirmed (rejected unhandled) ∷
  row (sealed , num 3) failed (rejected unhandled) ∷
  row (sealed , num 3) unknown (rejected unhandled) ∷
  row (sealed , num 3) found-published (rejected unhandled) ∷
  row (sealed , num 3) found-absent (rejected unhandled) ∷
  row (sealed , num 4) (append (num 0)) (rejected unhandled) ∷
  row (sealed , num 4) (append (num 1)) (rejected unhandled) ∷
  row (sealed , num 4) (append (num 2)) (rejected unhandled) ∷
  row (sealed , num 4) (append (num 3)) (rejected unhandled) ∷
  row (sealed , num 4) (append (num 4)) (rejected unhandled) ∷
  row (sealed , num 4) (append (num 5)) (rejected unhandled) ∷
  row (sealed , num 4) seal (rejected unhandled) ∷
  row (sealed , num 4) publish (accepted (publishing , num 4) (audit ∷ commit (num 4) ∷ [])) ∷
  row (sealed , num 4) confirmed (rejected unhandled) ∷
  row (sealed , num 4) failed (rejected unhandled) ∷
  row (sealed , num 4) unknown (rejected unhandled) ∷
  row (sealed , num 4) found-published (rejected unhandled) ∷
  row (sealed , num 4) found-absent (rejected unhandled) ∷
  row (publishing , num 1) (append (num 0)) (rejected unhandled) ∷
  row (publishing , num 1) (append (num 1)) (rejected unhandled) ∷
  row (publishing , num 1) (append (num 2)) (rejected unhandled) ∷
  row (publishing , num 1) (append (num 3)) (rejected unhandled) ∷
  row (publishing , num 1) (append (num 4)) (rejected unhandled) ∷
  row (publishing , num 1) (append (num 5)) (rejected unhandled) ∷
  row (publishing , num 1) seal (rejected unhandled) ∷
  row (publishing , num 1) publish (rejected unhandled) ∷
  row (publishing , num 1) confirmed (accepted (published , num 1) []) ∷
  row (publishing , num 1) failed (accepted (sealed , num 1) []) ∷
  row (publishing , num 1) unknown (accepted (uncertain , num 1) []) ∷
  row (publishing , num 1) found-published (rejected unhandled) ∷
  row (publishing , num 1) found-absent (rejected unhandled) ∷
  row (publishing , num 2) (append (num 0)) (rejected unhandled) ∷
  row (publishing , num 2) (append (num 1)) (rejected unhandled) ∷
  row (publishing , num 2) (append (num 2)) (rejected unhandled) ∷
  row (publishing , num 2) (append (num 3)) (rejected unhandled) ∷
  row (publishing , num 2) (append (num 4)) (rejected unhandled) ∷
  row (publishing , num 2) (append (num 5)) (rejected unhandled) ∷
  row (publishing , num 2) seal (rejected unhandled) ∷
  row (publishing , num 2) publish (rejected unhandled) ∷
  row (publishing , num 2) confirmed (accepted (published , num 2) []) ∷
  row (publishing , num 2) failed (accepted (sealed , num 2) []) ∷
  row (publishing , num 2) unknown (accepted (uncertain , num 2) []) ∷
  row (publishing , num 2) found-published (rejected unhandled) ∷
  row (publishing , num 2) found-absent (rejected unhandled) ∷
  row (publishing , num 3) (append (num 0)) (rejected unhandled) ∷
  row (publishing , num 3) (append (num 1)) (rejected unhandled) ∷
  row (publishing , num 3) (append (num 2)) (rejected unhandled) ∷
  row (publishing , num 3) (append (num 3)) (rejected unhandled) ∷
  row (publishing , num 3) (append (num 4)) (rejected unhandled) ∷
  row (publishing , num 3) (append (num 5)) (rejected unhandled) ∷
  row (publishing , num 3) seal (rejected unhandled) ∷
  row (publishing , num 3) publish (rejected unhandled) ∷
  row (publishing , num 3) confirmed (accepted (published , num 3) []) ∷
  row (publishing , num 3) failed (accepted (sealed , num 3) []) ∷
  row (publishing , num 3) unknown (accepted (uncertain , num 3) []) ∷
  row (publishing , num 3) found-published (rejected unhandled) ∷
  row (publishing , num 3) found-absent (rejected unhandled) ∷
  row (publishing , num 4) (append (num 0)) (rejected unhandled) ∷
  row (publishing , num 4) (append (num 1)) (rejected unhandled) ∷
  row (publishing , num 4) (append (num 2)) (rejected unhandled) ∷
  row (publishing , num 4) (append (num 3)) (rejected unhandled) ∷
  row (publishing , num 4) (append (num 4)) (rejected unhandled) ∷
  row (publishing , num 4) (append (num 5)) (rejected unhandled) ∷
  row (publishing , num 4) seal (rejected unhandled) ∷
  row (publishing , num 4) publish (rejected unhandled) ∷
  row (publishing , num 4) confirmed (accepted (published , num 4) []) ∷
  row (publishing , num 4) failed (accepted (sealed , num 4) []) ∷
  row (publishing , num 4) unknown (accepted (uncertain , num 4) []) ∷
  row (publishing , num 4) found-published (rejected unhandled) ∷
  row (publishing , num 4) found-absent (rejected unhandled) ∷
  row (published , num 1) (append (num 0)) (rejected terminated) ∷
  row (published , num 1) (append (num 1)) (rejected terminated) ∷
  row (published , num 1) (append (num 2)) (rejected terminated) ∷
  row (published , num 1) (append (num 3)) (rejected terminated) ∷
  row (published , num 1) (append (num 4)) (rejected terminated) ∷
  row (published , num 1) (append (num 5)) (rejected terminated) ∷
  row (published , num 1) seal (rejected terminated) ∷
  row (published , num 1) publish (rejected terminated) ∷
  row (published , num 1) confirmed (rejected terminated) ∷
  row (published , num 1) failed (rejected terminated) ∷
  row (published , num 1) unknown (rejected terminated) ∷
  row (published , num 1) found-published (rejected terminated) ∷
  row (published , num 1) found-absent (rejected terminated) ∷
  row (uncertain , num 1) (append (num 0)) (rejected unhandled) ∷
  row (uncertain , num 1) (append (num 1)) (rejected unhandled) ∷
  row (uncertain , num 1) (append (num 2)) (rejected unhandled) ∷
  row (uncertain , num 1) (append (num 3)) (rejected unhandled) ∷
  row (uncertain , num 1) (append (num 4)) (rejected unhandled) ∷
  row (uncertain , num 1) (append (num 5)) (rejected unhandled) ∷
  row (uncertain , num 1) seal (rejected unhandled) ∷
  row (uncertain , num 1) publish (rejected denied-pending) ∷
  row (uncertain , num 1) confirmed (rejected unhandled) ∷
  row (uncertain , num 1) failed (rejected unhandled) ∷
  row (uncertain , num 1) unknown (rejected unhandled) ∷
  row (uncertain , num 1) found-published (accepted (published , num 1) []) ∷
  row (uncertain , num 1) found-absent (accepted (sealed , num 1) []) ∷
  row (published , num 2) (append (num 0)) (rejected terminated) ∷
  row (published , num 2) (append (num 1)) (rejected terminated) ∷
  row (published , num 2) (append (num 2)) (rejected terminated) ∷
  row (published , num 2) (append (num 3)) (rejected terminated) ∷
  row (published , num 2) (append (num 4)) (rejected terminated) ∷
  row (published , num 2) (append (num 5)) (rejected terminated) ∷
  row (published , num 2) seal (rejected terminated) ∷
  row (published , num 2) publish (rejected terminated) ∷
  row (published , num 2) confirmed (rejected terminated) ∷
  row (published , num 2) failed (rejected terminated) ∷
  row (published , num 2) unknown (rejected terminated) ∷
  row (published , num 2) found-published (rejected terminated) ∷
  row (published , num 2) found-absent (rejected terminated) ∷
  row (uncertain , num 2) (append (num 0)) (rejected unhandled) ∷
  row (uncertain , num 2) (append (num 1)) (rejected unhandled) ∷
  row (uncertain , num 2) (append (num 2)) (rejected unhandled) ∷
  row (uncertain , num 2) (append (num 3)) (rejected unhandled) ∷
  row (uncertain , num 2) (append (num 4)) (rejected unhandled) ∷
  row (uncertain , num 2) (append (num 5)) (rejected unhandled) ∷
  row (uncertain , num 2) seal (rejected unhandled) ∷
  row (uncertain , num 2) publish (rejected denied-pending) ∷
  row (uncertain , num 2) confirmed (rejected unhandled) ∷
  row (uncertain , num 2) failed (rejected unhandled) ∷
  row (uncertain , num 2) unknown (rejected unhandled) ∷
  row (uncertain , num 2) found-published (accepted (published , num 2) []) ∷
  row (uncertain , num 2) found-absent (accepted (sealed , num 2) []) ∷
  row (published , num 3) (append (num 0)) (rejected terminated) ∷
  row (published , num 3) (append (num 1)) (rejected terminated) ∷
  row (published , num 3) (append (num 2)) (rejected terminated) ∷
  row (published , num 3) (append (num 3)) (rejected terminated) ∷
  row (published , num 3) (append (num 4)) (rejected terminated) ∷
  row (published , num 3) (append (num 5)) (rejected terminated) ∷
  row (published , num 3) seal (rejected terminated) ∷
  row (published , num 3) publish (rejected terminated) ∷
  row (published , num 3) confirmed (rejected terminated) ∷
  row (published , num 3) failed (rejected terminated) ∷
  row (published , num 3) unknown (rejected terminated) ∷
  row (published , num 3) found-published (rejected terminated) ∷
  row (published , num 3) found-absent (rejected terminated) ∷
  row (uncertain , num 3) (append (num 0)) (rejected unhandled) ∷
  row (uncertain , num 3) (append (num 1)) (rejected unhandled) ∷
  row (uncertain , num 3) (append (num 2)) (rejected unhandled) ∷
  row (uncertain , num 3) (append (num 3)) (rejected unhandled) ∷
  row (uncertain , num 3) (append (num 4)) (rejected unhandled) ∷
  row (uncertain , num 3) (append (num 5)) (rejected unhandled) ∷
  row (uncertain , num 3) seal (rejected unhandled) ∷
  row (uncertain , num 3) publish (rejected denied-pending) ∷
  row (uncertain , num 3) confirmed (rejected unhandled) ∷
  row (uncertain , num 3) failed (rejected unhandled) ∷
  row (uncertain , num 3) unknown (rejected unhandled) ∷
  row (uncertain , num 3) found-published (accepted (published , num 3) []) ∷
  row (uncertain , num 3) found-absent (accepted (sealed , num 3) []) ∷
  row (published , num 4) (append (num 0)) (rejected terminated) ∷
  row (published , num 4) (append (num 1)) (rejected terminated) ∷
  row (published , num 4) (append (num 2)) (rejected terminated) ∷
  row (published , num 4) (append (num 3)) (rejected terminated) ∷
  row (published , num 4) (append (num 4)) (rejected terminated) ∷
  row (published , num 4) (append (num 5)) (rejected terminated) ∷
  row (published , num 4) seal (rejected terminated) ∷
  row (published , num 4) publish (rejected terminated) ∷
  row (published , num 4) confirmed (rejected terminated) ∷
  row (published , num 4) failed (rejected terminated) ∷
  row (published , num 4) unknown (rejected terminated) ∷
  row (published , num 4) found-published (rejected terminated) ∷
  row (published , num 4) found-absent (rejected terminated) ∷
  row (uncertain , num 4) (append (num 0)) (rejected unhandled) ∷
  row (uncertain , num 4) (append (num 1)) (rejected unhandled) ∷
  row (uncertain , num 4) (append (num 2)) (rejected unhandled) ∷
  row (uncertain , num 4) (append (num 3)) (rejected unhandled) ∷
  row (uncertain , num 4) (append (num 4)) (rejected unhandled) ∷
  row (uncertain , num 4) (append (num 5)) (rejected unhandled) ∷
  row (uncertain , num 4) seal (rejected unhandled) ∷
  row (uncertain , num 4) publish (rejected denied-pending) ∷
  row (uncertain , num 4) confirmed (rejected unhandled) ∷
  row (uncertain , num 4) failed (rejected unhandled) ∷
  row (uncertain , num 4) unknown (rejected unhandled) ∷
  row (uncertain , num 4) found-published (accepted (published , num 4) []) ∷
  row (uncertain , num 4) found-absent (accepted (sealed , num 4) []) ∷
  []

Every : {A : Type} → (A → Type) → List A → Type
Every P [] = Unit
Every P (x ∷ xs) = P x × Every P xs

-- Each row is a step of `P`, with its states written by `at`.

record Follows {S : Type} (P : Protocol S) : Type where
  field
    at : Phase × Bytes → S
    starts : at (writing , num 0) ≡ initial P
    answers : Every (λ r → onto at (outcome r) ≡ step P (at (from r)) (input r)) rows
    shows : Every (λ r → from r ≡ observe P (at (from r))) rows

open Follows public

appended : Input → Bool
appended (append _) = true
appended _ = false

Statement : Type
Statement =
  Follows coded
  × ((s : Code × Bytes) (i : Input) → terminal coded s ≡ true → refuses (step coded s i) ≡ true)
  × ((s t : Code × Bytes) (i : Input) (sent : List Command) →
      step coded s i ≡ accepted t sent → appended i ≡ false → snd (observe coded s) ≡ snd (observe coded t))
