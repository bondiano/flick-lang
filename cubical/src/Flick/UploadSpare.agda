-- The phase in three bits: eight codes for five phases. The other three are
-- no phase, and the implementation does something with them all the same.
module Flick.UploadSpare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.List
open import Cubical.Data.Maybe
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using (Fin; fzero; fsuc)
open import Cubical.Relation.Nullary
open import Flick.Protocol
open import Flick.Upload
open import Flick.UploadLaws

Bits : Type
Bits = Fin 8

fit : Code → Bits
fit c0 = c0
fit c1 = c1
fit c2 = c2
fit c3 = c3
fit c4 = c4

read : Bits → Maybe Code
read c0 = just c0
read c1 = just c1
read c2 = just c2
read c3 = just c3
read c4 = just c4
read _ = nothing

read-fit : (c : Code) → read (fit c) ≡ just c
read-fit c0 = refl
read-fit c1 = refl
read-fit c2 = refl
read-fit c3 = refl
read-fit c4 = refl

store : Code × Bytes → Bits × Bytes
store (c , b) = fit c , b

-- A code that is no phase starts anew, and says that it is the end.

run : Maybe Code → Bytes → Input → Decision (Bits × Bytes) Command Reason
run (just c) b i = onto store (coded-step (c , b) i)
run nothing b i = accepted (c0 , b) []

shown : Maybe Code → Phase
shown (just c) = name c
shown nothing = writing

ended : Maybe Code → Bytes → Bool
ended (just c) b = terminal coded (c , b)
ended nothing b = true

stored : Protocol (Bits × Bytes)
initial stored = c0 , fzero
step stored (c , b) = run (read c) b
observe stored (c , b) = shown (read c) , b
terminal stored (c , b) = ended (read c) b

-- Each operation agrees on the codes that are a phase,

stored-keeps : Preserves store coded stored
on-initial stored-keeps = refl
on-step stored-keeps (c , b) i = cong (λ m → run m b i) (sym (read-fit c))
on-observe stored-keeps (c , b) = cong (λ m → shown m , b) (sym (read-fit c))
on-terminal stored-keeps (c , b) = cong (λ m → ended m b) (sym (read-fit c))

-- and that is not enough for a path: `store` misses the last code,

no-path : ¬ isEquiv store
no-path all = nothing≢just (sym (read-fit _) ∙ cong (λ s → read (fst s)) hit)
  where
  last : Bits × Bytes
  last = fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , fzero
  hit : store (fst (equiv-proof all last .fst)) ≡ last
  hit = snd (equiv-proof all last .fst)
  nothing≢just : ¬ just (fst (fst (equiv-proof all last .fst))) ≡ nothing
  nothing≢just e = ¬just≡nothing e

-- and there the law is false.

law-fails : ¬ EndRefuses stored
law-fails ends =
  false≢true (ends (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , fzero) seal refl)

-- First way: keep only the codes that are a phase. This is an equivalence,
-- and its proof is the price.

is-code : Bits → Bool
is-code c = is-just (read c)
  where
  is-just : Maybe Code → Bool
  is-just (just _) = true
  is-just nothing = false

valid : Code ≃ (Σ[ c ∈ Bits ] is-code c ≡ true)
valid = isoToEquiv (iso to from
  (λ (c , e) → Σ≡Prop (λ _ → isSetBool _ _) (fit-from c e))
  λ { c0 → refl ; c1 → refl ; c2 → refl ; c3 → refl ; c4 → refl })
  where
  to : Code → Σ[ c ∈ Bits ] is-code c ≡ true
  to c0 = c0 , refl
  to c1 = c1 , refl
  to c2 = c2 , refl
  to c3 = c3 , refl
  to c4 = c4 , refl
  from : (Σ[ c ∈ Bits ] is-code c ≡ true) → Code
  from (c0 , _) = c0
  from (c1 , _) = c1
  from (c2 , _) = c2
  from (c3 , _) = c3
  from (c4 , _) = c4
  from (fsuc (fsuc (fsuc (fsuc (fsuc _)))) , e) = ⊥.rec (false≢true e)
  fit-from : (c : Bits) (e : is-code c ≡ true) → fst (to (from (c , e))) ≡ c
  fit-from c0 e = refl
  fit-from c1 e = refl
  fit-from c2 e = refl
  fit-from c3 e = refl
  fit-from c4 e = refl
  fit-from (fsuc (fsuc (fsuc (fsuc (fsuc _))))) e = ⊥.rec (false≢true e)

-- Second way: a relation. Every state that a run comes to is the code of a
-- phase, and there the law holds.

data Reached : Bits × Bytes → Type where
  first : Reached (initial stored)
  then : (s : Bits × Bytes) (i : Input) → Reached s → Reached (next s (step stored s i))

is-stored : {s : Bits × Bytes} → Reached s → Σ[ t ∈ Code × Bytes ] store t ≡ s
is-stored first = (c0 , fzero) , refl
is-stored (then s i before) =
  next t (coded-step t i) ,
  kept (coded-step t i) ∙ cong₂ next e (on-step stored-keeps t i ∙ cong (λ s → step stored s i) e)
  where
  t = fst (is-stored before)
  e = snd (is-stored before)
  kept : (d : Decision (Code × Bytes) Command Reason) →
    store (next t d) ≡ next (store t) (onto store d)
  kept (accepted _ _) = refl
  kept (rejected _) = refl

law-of-runs : (s : Bits × Bytes) (i : Input) → Reached s →
  terminal stored s ≡ true → refuses (step stored s i) ≡ true
law-of-runs s i before e =
  subst (λ s → refuses (step stored s i) ≡ true) at
    (cong refuses (sym (on-step stored-keeps t i))
      ∙ kept (coded-step t i)
      ∙ end-refuses-coded t i (on-terminal stored-keeps t ∙ cong (terminal stored) at ∙ e))
  where
  t = fst (is-stored before)
  at = snd (is-stored before)
  kept : (d : Decision (Code × Bytes) Command Reason) → refuses (onto store d) ≡ refuses d
  kept (accepted _ _) = refl
  kept (rejected _) = refl
