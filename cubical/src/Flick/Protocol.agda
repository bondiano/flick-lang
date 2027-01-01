-- A protocol over a carrier of states, and when two are the same protocol.
module Flick.Protocol where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool
open import Cubical.Data.List
open import Cubical.Data.Sigma

data Decision (S Command Reason : Type) : Type where
  accepted : S → List Command → Decision S Command Reason
  rejected : Reason → Decision S Command Reason

module _ {Command Reason : Type} where

  -- Only the next state changes. Commands keep their order, and a rejection
  -- its reason.
  onto : {S T : Type} → (S → T) → Decision S Command Reason → Decision T Command Reason
  onto f (accepted s commands) = accepted (f s) commands
  onto f (rejected reason) = rejected reason

  commands : {S : Type} → Decision S Command Reason → List Command
  commands (accepted _ sent) = sent
  commands (rejected _) = []

  refuses : {S : Type} → Decision S Command Reason → Bool
  refuses (accepted _ _) = false
  refuses (rejected _) = true

-- Inputs, commands, reasons and what others see are the same on both sides.

module Over (Input Command Reason View : Type) where

  record Protocol (S : Type) : Type where
    field
      initial : S
      step : S → Input → Decision S Command Reason
      observe : S → View
      terminal : S → Bool

  open Protocol public

  -- What has to be proved first, and only once: a square for each operation.

  record Preserves {S T : Type} (f : S → T) (A : Protocol S) (B : Protocol T) : Type where
    field
      on-initial : f (initial A) ≡ initial B
      on-step : (s : S) (i : Input) → onto f (step A s i) ≡ step B (f s) i
      on-observe : (s : S) → observe A s ≡ observe B (f s)
      on-terminal : (s : S) → terminal A s ≡ terminal B (f s)

  open Preserves public

  -- From these and an equivalence of the states there is a path between the
  -- two structures: the half of the structure identity principle that a
  -- transfer needs.

  Structured : Type₁
  Structured = Σ[ S ∈ Type ] Protocol S

  module _ {S T : Type} (e : S ≃ T) where

    decided : (d : Decision S Command Reason) →
      PathP (λ i → Decision (ua e i) Command Reason) d (onto (equivFun e) d)
    decided (accepted s sent) i = accepted (ua-gluePath e (refl {x = equivFun e s}) i) sent
    decided (rejected reason) i = rejected reason

    same : (A : Protocol S) (B : Protocol T) → Preserves (equivFun e) A B →
      Path Structured (S , A) (T , B)
    same A B keeps i = ua e i , structure
      where
      structure : Protocol (ua e i)
      initial structure = ua-gluePath e (on-initial keeps) i
      step structure = ua→ {e = e} {B = λ i → Input → Decision (ua e i) Command Reason}
        {f₁ = step B}
        (λ s → funExt λ input → decided (step A s input) ▷ on-step keeps s input) i
      observe structure = ua→ {e = e} {B = λ _ → View} {f₁ = observe B} (on-observe keeps) i
      terminal structure = ua→ {e = e} {B = λ _ → Bool} {f₁ = terminal B} (on-terminal keeps) i

  -- A law speaks of a protocol, whatever its states are. Each holds on the
  -- other side for the price of one line.

  Law : Type₁
  Law = {S : Type} → Protocol S → Type

  transfer : (L : Law) {S T : Type} (e : S ≃ T) {A : Protocol S} {B : Protocol T} →
    Preserves (equivFun e) A B → L A → L B
  transfer L e keeps = subst (λ P → L (snd P)) (same e _ _ keeps)
