-- Six other implementations of the upload, each with one thing changed. Their
-- states are in step with the phases as before, and each still refuses
-- everything at the end. But none is the same protocol, and the proof fails at
-- the operation that was changed.
module Flick.UploadWrong where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.List
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin using (Fin; fzero; fsuc)
open import Cubical.Relation.Nullary
open import Flick.Protocol
open import Flick.Upload
open import Flick.UploadLaws

Outcome : Type
Outcome = Decision (Code × Bytes) Command Reason

-- What is read of an outcome to tell two apart

code-of : Outcome → ℕ
code-of (accepted (c , _) _) = number c
  where
  number : Code → ℕ
  number c0 = 0
  number c1 = 1
  number c2 = 2
  number c3 = 3
  number c4 = 4
code-of (rejected _) = 9

audit-first : Outcome → Bool
audit-first (accepted _ (audit ∷ _)) = true
audit-first _ = false

is-pending : Outcome → Bool
is-pending (rejected denied-pending) = true
is-pending _ = false

-- `coded` with a change of its decisions. Where it says nothing, they stay.

patched : (Code × Bytes → Input → Outcome → Outcome) → Protocol (Code × Bytes)
initial (patched change) = initial coded
step (patched change) s i = change s i (coded-step s i)
observe (patched change) = observe coded
terminal (patched change) = terminal coded

still-ends : (change : Code × Bytes → Input → Outcome → Outcome) →
  ((b : Bytes) (i : Input) (d : Outcome) → change (c4 , b) i d ≡ d) → EndRefuses (patched change)
still-ends change same (c , b) i = at c
  where
  at : (c : Code) → terminal coded (c , b) ≡ true → refuses (step (patched change) (c , b) i) ≡ true
  at c0 e = ⊥.rec (false≢true e)
  at c1 e = ⊥.rec (false≢true e)
  at c2 e = ⊥.rec (false≢true e)
  at c3 e = ⊥.rec (false≢true e)
  at c4 e = cong refuses (same b i _) ∙ end-refuses-coded (c4 , b) i refl

-- It starts with the file closed.

closed-first : Protocol (Code × Bytes)
closed-first = record coded { initial = c1 , fzero }

closed-first-ends : EndRefuses closed-first
closed-first-ends = end-refuses-coded

closed-first-wrong : ¬ Preserves to-code named closed-first
closed-first-wrong keeps =
  znots (cong (λ s → code-of (accepted s [])) (on-initial keeps))

-- It takes silence for success: another target of a trusted input.

silence : Code × Bytes → Input → Outcome → Outcome
silence (c2 , b) unknown _ = accepted (c4 , b) []
silence _ _ d = d

silence-ends : EndRefuses (patched silence)
silence-ends = still-ends silence λ b i d → refl

silence-wrong : ¬ Preserves to-code named (patched silence)
silence-wrong keeps =
  3≠4 (cong code-of (on-step keeps (publishing , fzero) unknown))
  where
  3≠4 : ¬ 3 ≡ 4
  3≠4 e = znots (injSuc (injSuc (injSuc e)))

-- It commits before the audit.

commit-first : Code × Bytes → Input → Outcome → Outcome
commit-first (c1 , b) publish _ = accepted (c2 , b) (commit b ∷ audit ∷ [])
commit-first _ _ d = d

commit-first-ends : EndRefuses (patched commit-first)
commit-first-ends = still-ends commit-first λ b i d → refl

commit-first-wrong : ¬ Preserves to-code named (patched commit-first)
commit-first-wrong keeps =
  true≢false (cong audit-first (on-step keeps (sealed , fzero) publish))

-- It refuses for another reason.

other-reason : Code × Bytes → Input → Outcome → Outcome
other-reason (c3 , b) publish _ = rejected unhandled
other-reason _ _ d = d

other-reason-ends : EndRefuses (patched other-reason)
other-reason-ends = still-ends other-reason λ b i d → refl

other-reason-wrong : ¬ Preserves to-code named (patched other-reason)
other-reason-wrong keeps =
  true≢false (cong is-pending (on-step keeps (uncertain , fzero) publish))

-- It shows an upload whose fate is not known as published.

hides-doubt : Protocol (Code × Bytes)
hides-doubt = record coded { observe = show }
  where
  show : Code × Bytes → View
  show (c3 , b) = published , b
  show s = observe coded s

hides-doubt-ends : EndRefuses hides-doubt
hides-doubt-ends = end-refuses-coded

hides-doubt-wrong : ¬ Preserves to-code named hides-doubt
hides-doubt-wrong keeps =
  false≢true (cong (terminal named) (on-observe keeps (uncertain , fzero)))

-- It says of each state that it is the end.

ends-early : Protocol (Code × Bytes)
ends-early = record coded { terminal = λ _ → true }

ends-early-wrong : ¬ Preserves to-code named ends-early
ends-early-wrong keeps = false≢true (on-terminal keeps (writing , fzero))

-- Of these, only the last one breaks the law of the end too.

ends-early-breaks : ¬ EndRefuses ends-early
ends-early-breaks ends = false≢true (ends (c1 , fzero) publish refl)
