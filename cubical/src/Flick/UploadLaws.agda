-- The laws of the upload, proved with names and moved to numbers: along the
-- path of the structures, and by the squares alone.
module Flick.UploadLaws where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.List
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Data.SumFin using (Fin; fzero; fsuc; toℕ)
open import Flick.Protocol
open import Flick.Upload

-- First, and once: each operation agrees.

to-code : Phase × Bytes → Code × Bytes
to-code = equivFun states

choose : {S T : Type} (f : S → T) (b : Bool) (d e : Decision S Command Reason) →
  onto f (if b then d else e) ≡ (if b then onto f d else onto f e)
choose f true d e = refl
choose f false d e = refl

same-step : (s : Phase × Bytes) (i : Input) →
  onto to-code (named-step s i) ≡ coded-step (to-code s) i
same-step (writing , b) (append fzero) = refl
same-step (writing , b) (append (fsuc c)) =
  choose to-code (at-most-four (toℕ b + suc (toℕ c))) _ _
same-step (writing , fzero) seal = refl
same-step (writing , fsuc b) seal = refl
same-step (writing , b) publish = refl
same-step (writing , b) confirmed = refl
same-step (writing , b) failed = refl
same-step (writing , b) unknown = refl
same-step (writing , b) found-published = refl
same-step (writing , b) found-absent = refl
same-step (sealed , b) (append c) = refl
same-step (sealed , b) seal = refl
same-step (sealed , b) publish = refl
same-step (sealed , b) confirmed = refl
same-step (sealed , b) failed = refl
same-step (sealed , b) unknown = refl
same-step (sealed , b) found-published = refl
same-step (sealed , b) found-absent = refl
same-step (publishing , b) (append c) = refl
same-step (publishing , b) seal = refl
same-step (publishing , b) publish = refl
same-step (publishing , b) confirmed = refl
same-step (publishing , b) failed = refl
same-step (publishing , b) unknown = refl
same-step (publishing , b) found-published = refl
same-step (publishing , b) found-absent = refl
same-step (uncertain , b) (append c) = refl
same-step (uncertain , b) seal = refl
same-step (uncertain , b) publish = refl
same-step (uncertain , b) confirmed = refl
same-step (uncertain , b) failed = refl
same-step (uncertain , b) unknown = refl
same-step (uncertain , b) found-published = refl
same-step (uncertain , b) found-absent = refl
same-step (published , b) (append c) = refl
same-step (published , b) seal = refl
same-step (published , b) publish = refl
same-step (published , b) confirmed = refl
same-step (published , b) failed = refl
same-step (published , b) unknown = refl
same-step (published , b) found-published = refl
same-step (published , b) found-absent = refl

same-view : (s : Phase × Bytes) → s ≡ observe coded (to-code s)
same-view (p , b) = cong (_, b) (sym (name-code p))

same-end : (s : Phase × Bytes) → terminal named s ≡ terminal coded (to-code s)
same-end (writing , _) = refl
same-end (sealed , _) = refl
same-end (publishing , _) = refl
same-end (uncertain , _) = refl
same-end (published , _) = refl

keeps : Preserves to-code named coded
on-initial keeps = refl
on-step keeps = same-step
on-observe keeps = same-view
on-terminal keeps = same-end

-- The laws, for a protocol with any states

EndRefuses : Law
EndRefuses {S} P = (s : S) (i : Input) → terminal P s ≡ true → refuses (step P s i) ≡ true

RefusalIsSilent : Law
RefusalIsSilent {S} P = (s : S) (i : Input) → refuses (step P s i) ≡ true → commands (step P s i) ≡ []

-- This one speaks of the next state. Only `append` changes the bytes.

appends : Input → Bool
appends (append _) = true
appends _ = false

BytesStay : Law
BytesStay {S} P = (s t : S) (i : Input) (sent : List Command) →
  step P s i ≡ accepted t sent → appends i ≡ false → snd (observe P s) ≡ snd (observe P t)

-- And this one of the states themselves: two that look alike are one.

ViewTells : Law
ViewTells {S} P = (s t : S) → observe P s ≡ observe P t → s ≡ t

-- Proved with names

end-refuses : EndRefuses named
end-refuses (writing , _) i e = ⊥.rec (false≢true e)
end-refuses (sealed , _) i e = ⊥.rec (false≢true e)
end-refuses (publishing , _) i e = ⊥.rec (false≢true e)
end-refuses (uncertain , _) i e = ⊥.rec (false≢true e)
end-refuses (published , _) i e = refl

refusal-is-silent : RefusalIsSilent named
refusal-is-silent s i = of (named-step s i)
  where
  of : {S : Type} (d : Decision S Command Reason) → refuses d ≡ true → commands d ≡ []
  of (accepted _ _) e = ⊥.rec (false≢true e)
  of (rejected _) _ = refl

-- The state after a decision, or `s` after a rejection.

next : {S : Type} → S → Decision S Command Reason → S
next s (accepted t _) = t
next s (rejected _) = s

bytes-stay : BytesStay named
bytes-stay s t i sent e other = stays s i other ∙ cong (λ d → snd (next s d)) e
  where
  stays : (s : Phase × Bytes) (i : Input) → appends i ≡ false → snd s ≡ snd (next s (named-step s i))
  stays s (append _) e = ⊥.rec (true≢false e)
  stays (writing , fzero) seal _ = refl
  stays (writing , fsuc b) seal _ = refl
  stays (sealed , b) seal _ = refl
  stays (publishing , b) seal _ = refl
  stays (uncertain , b) seal _ = refl
  stays (published , b) seal _ = refl
  stays (writing , b) publish _ = refl
  stays (sealed , b) publish _ = refl
  stays (publishing , b) publish _ = refl
  stays (uncertain , b) publish _ = refl
  stays (published , b) publish _ = refl
  stays (writing , b) confirmed _ = refl
  stays (sealed , b) confirmed _ = refl
  stays (publishing , b) confirmed _ = refl
  stays (uncertain , b) confirmed _ = refl
  stays (published , b) confirmed _ = refl
  stays (writing , b) failed _ = refl
  stays (sealed , b) failed _ = refl
  stays (publishing , b) failed _ = refl
  stays (uncertain , b) failed _ = refl
  stays (published , b) failed _ = refl
  stays (writing , b) unknown _ = refl
  stays (sealed , b) unknown _ = refl
  stays (publishing , b) unknown _ = refl
  stays (uncertain , b) unknown _ = refl
  stays (published , b) unknown _ = refl
  stays (writing , b) found-published _ = refl
  stays (sealed , b) found-published _ = refl
  stays (publishing , b) found-published _ = refl
  stays (uncertain , b) found-published _ = refl
  stays (published , b) found-published _ = refl
  stays (writing , b) found-absent _ = refl
  stays (sealed , b) found-absent _ = refl
  stays (publishing , b) found-absent _ = refl
  stays (uncertain , b) found-absent _ = refl
  stays (published , b) found-absent _ = refl

view-tells : ViewTells named
view-tells s t e = e

-- Moved along the path: a line for each

end-refuses-coded : EndRefuses coded
end-refuses-coded = transfer EndRefuses states keeps end-refuses

refusal-is-silent-coded : RefusalIsSilent coded
refusal-is-silent-coded = transfer RefusalIsSilent states keeps refusal-is-silent

bytes-stay-coded : BytesStay coded
bytes-stay-coded = transfer BytesStay states keeps bytes-stay

view-tells-coded : ViewTells coded
view-tells-coded = transfer ViewTells states keeps view-tells

-- Moved by the squares: each law needs its own way through them

back : Code × Bytes → Phase × Bytes
back = invEq states

end-refuses-by-squares : EndRefuses coded
end-refuses-by-squares t i e =
  subst (λ t → refuses (coded-step t i) ≡ true) (secEq states t)
    (cong refuses (sym (same-step (back t) i))
      ∙ kept (named-step (back t) i)
      ∙ end-refuses (back t) i (same-end (back t) ∙ cong (terminal coded) (secEq states t) ∙ e))
  where
  kept : (d : Decision (Phase × Bytes) Command Reason) → refuses (onto to-code d) ≡ refuses d
  kept (accepted _ _) = refl
  kept (rejected _) = refl

refusal-is-silent-by-squares : RefusalIsSilent coded
refusal-is-silent-by-squares t i e =
  subst (λ t → commands (coded-step t i) ≡ []) (secEq states t)
    (cong commands (sym (same-step (back t) i))
      ∙ kept (named-step (back t) i)
      ∙ refusal-is-silent (back t) i
          (kept′ (named-step (back t) i)
            ∙ cong refuses (same-step (back t) i)
            ∙ cong (λ t → refuses (coded-step t i)) (secEq states t) ∙ e))
  where
  kept : (d : Decision (Phase × Bytes) Command Reason) → commands (onto to-code d) ≡ commands d
  kept (accepted _ _) = refl
  kept (rejected _) = refl
  kept′ : (d : Decision (Phase × Bytes) Command Reason) → refuses d ≡ refuses (onto to-code d)
  kept′ (accepted _ _) = refl
  kept′ (rejected _) = refl

bytes-stay-by-squares : BytesStay coded
bytes-stay-by-squares t u i sent e other =
  cong snd (sym (secEq states t))
    ∙ bytes-stay (back t) (back u) i sent moved other
    ∙ cong snd (secEq states u)
  where
  there-and-back : (d : Decision (Phase × Bytes) Command Reason) → onto back (onto to-code d) ≡ d
  there-and-back (accepted s sent) =
    cong {B = λ _ → Decision (Phase × Bytes) Command Reason} (λ s → accepted s sent) (retEq states s)
  there-and-back (rejected _) = refl
  moved : named-step (back t) i ≡ accepted (back u) sent
  moved =
    sym (there-and-back (named-step (back t) i))
      ∙ cong (onto back) (same-step (back t) i ∙ cong (λ t → coded-step t i) (secEq states t) ∙ e)
