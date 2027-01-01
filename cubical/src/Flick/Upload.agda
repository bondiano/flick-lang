-- The machine of `examples/traced-upload` on all of its 25 states, with a name
-- for each phase, and the same with a number.
module Flick.Upload where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.List
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using (Fin; fzero; fsuc; toℕ; fromℕ)
open import Flick.Protocol

-- What both sides share

Bytes : Type
Bytes = Fin 5

data Input : Type where
  append : Fin 6 → Input
  seal publish : Input
  confirmed failed unknown found-published found-absent : Input

data Command : Type where
  audit : Command
  commit : Bytes → Command

data Reason : Type where
  guard-failed unhandled terminated denied-pending : Reason

data Phase : Type where
  writing sealed publishing uncertain published : Phase

View : Type
View = Phase × Bytes

open Over Input Command Reason View public

positive : ℕ → Bool
positive zero = false
positive (suc _) = true

at-most-four : ℕ → Bool
at-most-four (suc (suc (suc (suc (suc _))))) = false
at-most-four _ = true

-- Names: the rules in the order of the block

named-step : Phase × Bytes → Input → Decision (Phase × Bytes) Command Reason
named-step (writing , b) (append c) =
  if positive (toℕ c) and at-most-four (toℕ b + toℕ c)
  then accepted (writing , fromℕ (toℕ b + toℕ c)) []
  else rejected guard-failed
named-step (writing , b) seal =
  if positive (toℕ b) then accepted (sealed , b) [] else rejected guard-failed
named-step (sealed , b) publish = accepted (publishing , b) (audit ∷ commit b ∷ [])
named-step (uncertain , b) publish = rejected denied-pending
named-step (publishing , b) confirmed = accepted (published , b) []
named-step (publishing , b) failed = accepted (sealed , b) []
named-step (publishing , b) unknown = accepted (uncertain , b) []
named-step (uncertain , b) found-published = accepted (published , b) []
named-step (uncertain , b) found-absent = accepted (sealed , b) []
named-step (published , b) _ = rejected terminated
named-step _ _ = rejected unhandled

named : Protocol (Phase × Bytes)
initial named = writing , fzero
step named = named-step
observe named s = s
terminal named (published , _) = true
terminal named _ = false

-- Numbers: the rules by input, as an implementation might have them

Code : Type
Code = Fin 5

pattern c0 = fzero
pattern c1 = fsuc fzero
pattern c2 = fsuc (fsuc fzero)
pattern c3 = fsuc (fsuc (fsuc fzero))
pattern c4 = fsuc (fsuc (fsuc (fsuc fzero)))

otherwise : Code → Decision (Code × Bytes) Command Reason
otherwise c4 = rejected terminated
otherwise _ = rejected unhandled

coded-step : Code × Bytes → Input → Decision (Code × Bytes) Command Reason
coded-step (c0 , b) (append c) with toℕ c | toℕ b + toℕ c
... | zero | _ = rejected guard-failed
... | suc _ | total =
  if at-most-four total then accepted (c0 , fromℕ total) [] else rejected guard-failed
coded-step (c0 , fzero) seal = rejected guard-failed
coded-step (c0 , fsuc b) seal = accepted (c1 , fsuc b) []
coded-step (c1 , b) publish = accepted (c2 , b) (audit ∷ commit b ∷ [])
coded-step (c3 , b) publish = rejected denied-pending
coded-step (c2 , b) confirmed = accepted (c4 , b) []
coded-step (c3 , b) found-published = accepted (c4 , b) []
coded-step (c2 , b) failed = accepted (c1 , b) []
coded-step (c3 , b) found-absent = accepted (c1 , b) []
coded-step (c2 , b) unknown = accepted (c3 , b) []
coded-step (c , _) _ = otherwise c

name : Code → Phase
name c0 = writing
name c1 = sealed
name c2 = publishing
name c3 = uncertain
name c4 = published

coded : Protocol (Code × Bytes)
initial coded = c0 , fzero
step coded = coded-step
observe coded (c , b) = name c , b
terminal coded (c , _) = at-the-end c
  where
  at-the-end : Code → Bool
  at-the-end c4 = true
  at-the-end _ = false

-- One code for each phase

code : Phase → Code
code writing = c0
code sealed = c1
code publishing = c2
code uncertain = c3
code published = c4

name-code : (p : Phase) → name (code p) ≡ p
name-code writing = refl
name-code sealed = refl
name-code publishing = refl
name-code uncertain = refl
name-code published = refl

code-name : (c : Code) → code (name c) ≡ c
code-name c0 = refl
code-name c1 = refl
code-name c2 = refl
code-name c3 = refl
code-name c4 = refl

states : Phase × Bytes ≃ Code × Bytes
states = isoToEquiv (iso
  (λ (p , b) → code p , b) (λ (c , b) → name c , b)
  (λ (c , b) → cong (_, b) (code-name c)) (λ (p , b) → cong (_, b) (name-code p)))
