/-!
# One protocol in two representations

The control of the experiments in `cubical/`: what is moved there along a path
between two structures is moved here by a map that keeps each operation. The
model is the upload of `cubical/src/Flick/Upload.agda` on all of its 25 states.
-/

namespace Flick.Representation

inductive Decision (S C R : Type) where
  | accepted (next : S) (commands : List C)
  | rejected (reason : R)
  deriving DecidableEq

namespace Decision

/-- Only the next state changes. -/
def onto (f : S → T) : Decision S C R → Decision T C R
  | accepted s sent => accepted (f s) sent
  | rejected reason => rejected reason

def refuses : Decision S C R → Bool
  | accepted .. => false
  | rejected _ => true

def commands : Decision S C R → List C
  | accepted _ sent => sent
  | rejected _ => []

end Decision

structure Protocol (I C R V S : Type) where
  initial : S
  step : S → I → Decision S C R
  observe : S → V
  terminal : S → Bool

/-- `f` keeps each operation. It need not be one to one. -/
structure Preserves (f : S → T) (A : Protocol I C R V S) (B : Protocol I C R V T) : Prop where
  initial : f A.initial = B.initial
  step : ∀ s i, (A.step s i).onto f = B.step (f s) i
  observe : ∀ s, A.observe s = B.observe (f s)
  terminal : ∀ s, A.terminal s = B.terminal (f s)

/-! ## Laws of what can be seen

Such a law says of a state only what others see: its view, whether it is the end,
and a decision with the view of the next state. One theorem moves them all, and
it asks for no way back, only that `f` reaches every state. -/

abbrev Seen (I C R V : Type) := V → Bool → I → Decision V C R → Prop

variable {law : Seen I C R V}

def Protocol.Holds (P : Protocol I C R V S) (law : Seen I C R V) : Prop :=
  ∀ s i, law (P.observe s) (P.terminal s) i ((P.step s i).onto P.observe)

theorem Preserves.seen {A : Protocol I C R V S} {B : Protocol I C R V T}
    (keeps : Preserves f A B) (s : S) (i : I) :
    (B.step (f s) i).onto B.observe = (A.step s i).onto A.observe := by
  rw [← keeps.step]
  cases A.step s i <;> simp [Decision.onto, keeps.observe]

theorem Preserves.holds {A : Protocol I C R V S} {B : Protocol I C R V T}
    (keeps : Preserves f A B) (reaches : ∀ t, ∃ s, f s = t) (h : A.Holds law) :
    B.Holds law := by
  intro t i
  obtain ⟨s, rfl⟩ := reaches t
  rw [keeps.seen, ← keeps.observe, ← keeps.terminal]
  exact h s i

/-- Without `reaches`: of the states that a run reaches. Codes that stand for
nothing are left out by this, and by no equivalence. -/
inductive Protocol.Reached (P : Protocol I C R V S) : S → Prop where
  | start : P.Reached P.initial
  | next {sent : List C} : P.Reached s → P.step s i = .accepted t sent → P.Reached t

theorem Preserves.holds_of_runs {A : Protocol I C R V S} {B : Protocol I C R V T}
    (keeps : Preserves f A B) (h : A.Holds law) (t : T) (reached : B.Reached t) (i : I) :
    law (B.observe t) (B.terminal t) i ((B.step t i).onto B.observe) := by
  have back : ∃ s, f s = t := by
    induction reached with
    | start => exact ⟨_, keeps.initial⟩
    | @next _ i _ _ _ went ih =>
      obtain ⟨s, rfl⟩ := ih
      rw [← keeps.step] at went
      cases d : A.step s i with
      | accepted u sent =>
        rw [d] at went
        simp only [Decision.onto, Decision.accepted.injEq] at went
        exact ⟨u, went.1⟩
      | rejected reason => rw [d] at went; simp [Decision.onto] at went
  obtain ⟨s, rfl⟩ := back
  rw [keeps.seen, ← keeps.observe, ← keeps.terminal]
  exact h s i

end Flick.Representation
