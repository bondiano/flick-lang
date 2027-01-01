import Formal.Representation

/-! # The upload with names and with numbers -/

namespace Flick.Representation.Upload

inductive Phase where
  | writing | sealed | publishing | uncertain | published
  deriving DecidableEq

inductive Input where
  | append (chunk : Fin 6)
  | «seal» | publish | confirmed | failed | unknown | foundPublished | foundAbsent
  deriving DecidableEq

inductive Command where
  | audit
  | commit (bytes : Fin 5)
  deriving DecidableEq

inductive Reason where
  | guardFailed | unhandled | terminated | deniedPending
  deriving DecidableEq

abbrev View := Phase × Fin 5

def phases : List Phase := [.writing, .sealed, .publishing, .uncertain, .published]

def inputs : List Input :=
  (List.finRange 6).map .append ++
    [.seal, .publish, .confirmed, .failed, .unknown, .foundPublished, .foundAbsent]

instance (p : Phase → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ x ∈ phases, p x)
    ⟨fun h x => h x (by cases x <;> decide), fun h x _ => h x⟩

instance (p : Input → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ x ∈ inputs, p x)
    ⟨fun h x => h x (by cases x <;> simp [inputs]), fun h x _ => h x⟩

instance (p : View → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ a b, p (a, b)) ⟨fun h x => h x.1 x.2, fun h a b => h (a, b)⟩

def small (n : Nat) : Fin 5 := Fin.ofNat 5 n

def named : Protocol Input Command Reason View View where
  initial := (.writing, 0)
  step
    | (.writing, b), .append c =>
      if 0 < c.val ∧ b.val + c.val ≤ 4 then .accepted (.writing, small (b.val + c.val)) []
      else .rejected .guardFailed
    | (.writing, b), .seal => if 0 < b.val then .accepted (.sealed, b) [] else .rejected .guardFailed
    | (.sealed, b), .publish => .accepted (.publishing, b) [.audit, .commit b]
    | (.uncertain, _), .publish => .rejected .deniedPending
    | (.publishing, b), .confirmed => .accepted (.published, b) []
    | (.publishing, b), .failed => .accepted (.sealed, b) []
    | (.publishing, b), .unknown => .accepted (.uncertain, b) []
    | (.uncertain, b), .foundPublished => .accepted (.published, b) []
    | (.uncertain, b), .foundAbsent => .accepted (.sealed, b) []
    | (.published, _), _ => .rejected .terminated
    | _, _ => .rejected .unhandled
  observe s := s
  terminal s := s.1 == .published

def name : Fin 5 → Phase
  | 0 => .writing
  | 1 => .sealed
  | 2 => .publishing
  | 3 => .uncertain
  | 4 => .published

/-- The rules by input, as an implementation might have them. -/
def coded : Protocol Input Command Reason View (Fin 5 × Fin 5) where
  initial := (0, 0)
  step s i :=
    let (c, b) := s
    let other := .rejected (if c = 4 then .terminated else .unhandled)
    match i with
    | .append n =>
      if c ≠ 0 then other
      else if n = 0 ∨ 4 < b.val + n.val then .rejected .guardFailed
      else .accepted (0, small (b.val + n.val)) []
    | .seal =>
      if c ≠ 0 then other
      else if b = 0 then .rejected .guardFailed else .accepted (1, b) []
    | .publish =>
      if c = 1 then .accepted (2, b) [.audit, .commit b]
      else if c = 3 then .rejected .deniedPending else other
    | .confirmed => if c = 2 then .accepted (4, b) [] else other
    | .foundPublished => if c = 3 then .accepted (4, b) [] else other
    | .failed => if c = 2 then .accepted (1, b) [] else other
    | .foundAbsent => if c = 3 then .accepted (1, b) [] else other
    | .unknown => if c = 2 then .accepted (3, b) [] else other
  observe s := (name s.1, s.2)
  terminal s := s.1 == 4

def code : View → Fin 5 × Fin 5
  | (.writing, b) => (0, b)
  | (.sealed, b) => (1, b)
  | (.publishing, b) => (2, b)
  | (.uncertain, b) => (3, b)
  | (.published, b) => (4, b)

/-! ## First, and once -/

theorem keeps : Preserves code named coded where
  initial := rfl
  step := by decide +kernel
  observe := by decide
  terminal := by decide

theorem reaches : ∀ t, ∃ s, code s = t := fun (c, b) =>
  ⟨(name c, b), by revert c b; decide⟩

/-! ## The laws -/

def EndRefuses : Seen Input Command Reason View := fun _ ended _ d => ended = true → d.refuses = true

def RefusalIsSilent : Seen Input Command Reason View := fun _ _ _ d => d.refuses = true → d.commands = []

def appends : Input → Bool
  | .append _ => true
  | _ => false

def BytesStay : Seen Input Command Reason View := fun seen _ i d =>
  appends i = false → match d with
    | .accepted next _ => next.2 = seen.2
    | .rejected _ => True

theorem end_refuses : named.Holds EndRefuses := by
  rintro ⟨p, b⟩ i e
  cases p <;> first | rfl | cases e

theorem refusal_is_silent : named.Holds RefusalIsSilent := by
  intro s i
  cases named.step s i <;> simp [Decision.onto, Decision.refuses, Decision.commands, RefusalIsSilent]

theorem bytes_stay : named.Holds BytesStay := by
  rintro ⟨p, b⟩ i e
  cases i <;> cases p <;> first | trivial | rfl | cases e | skip
  by_cases h : 0 < b.val <;> simp [named, h, Decision.onto]

/-! Moved: a line for each. -/

theorem end_refuses_coded : coded.Holds EndRefuses := keeps.holds reaches end_refuses
theorem refusal_is_silent_coded : coded.Holds RefusalIsSilent := keeps.holds reaches refusal_is_silent
theorem bytes_stay_coded : coded.Holds BytesStay := keeps.holds reaches bytes_stay

/-- "Two states that look alike are one" speaks of the states themselves, not only
of what is seen, so it is moved by hand. -/
theorem view_tells_coded (s t) (alike : coded.observe s = coded.observe t) : s = t := by
  obtain ⟨s, rfl⟩ := reaches s
  obtain ⟨t, rfl⟩ := reaches t
  rw [← keeps.observe, ← keeps.observe] at alike
  exact congrArg code alike

/-! ## Wrong ones

Each keeps the codes of the phases and changes one thing. The proof fails at the
operation that was changed; the law of the end is still true of the first five. -/

def patched (change : Fin 5 × Fin 5 → Input → Option (Decision (Fin 5 × Fin 5) Command Reason)) :
    Protocol Input Command Reason View (Fin 5 × Fin 5) :=
  { coded with step := fun s i => (change s i).getD (coded.step s i) }

def closedFirst := { coded with initial := (1, 0) }

/-- It takes silence for success. -/
def silence := patched fun
  | (2, b), .unknown => some (.accepted (4, b) [])
  | _, _ => none

def commitFirst := patched fun
  | (1, b), .publish => some (.accepted (2, b) [.commit b, .audit])
  | _, _ => none

def otherReason := patched fun
  | (3, _), .publish => some (.rejected .unhandled)
  | _, _ => none

def hidesDoubt := { coded with observe := fun s => (if s.1 = 3 then Phase.published else name s.1, s.2) }

def endsEarly := { coded with terminal := fun _ => true }

theorem closed_first : closedFirst.Holds EndRefuses ∧ ¬ Preserves code named closedFirst :=
  ⟨end_refuses_coded, fun k => absurd k.initial (by decide)⟩

theorem silence_wrong : silence.Holds EndRefuses ∧ ¬ Preserves code named silence :=
  ⟨fun (c, b) => by unfold EndRefuses; revert c b; decide +kernel,
    fun k => absurd (k.step (.publishing, 0) .unknown) (by decide)⟩

theorem commit_first : commitFirst.Holds EndRefuses ∧ ¬ Preserves code named commitFirst :=
  ⟨fun (c, b) => by unfold EndRefuses; revert c b; decide +kernel,
    fun k => absurd (k.step (.sealed, 0) .publish) (by decide)⟩

theorem other_reason : otherReason.Holds EndRefuses ∧ ¬ Preserves code named otherReason :=
  ⟨fun (c, b) => by unfold EndRefuses; revert c b; decide +kernel,
    fun k => absurd (k.step (.uncertain, 0) .publish) (by decide)⟩

theorem hides_doubt : hidesDoubt.Holds EndRefuses ∧ ¬ Preserves code named hidesDoubt :=
  ⟨fun (c, b) => by unfold EndRefuses; revert c b; decide +kernel,
    fun k => absurd (k.observe (.uncertain, 0)) (by decide)⟩

theorem ends_early : ¬ endsEarly.Holds EndRefuses ∧ ¬ Preserves code named endsEarly :=
  ⟨fun h => absurd (h (1, 0) .publish rfl) (by decide),
    fun k => absurd (k.terminal (.writing, 0)) (by decide)⟩

/-! ## Codes that are no phase

Three bits have eight codes. The other three start anew and say that they are
the end. Each operation is kept, and the law is true of what a run comes to, but
not of all codes. -/

def stored : Protocol Input Command Reason View (Fin 8 × Fin 5) where
  initial := (0, 0)
  step s i :=
    if h : s.1.val < 5 then (coded.step (⟨s.1, h⟩, s.2) i).onto fun t => (t.1.castLE (by decide), t.2)
    else .accepted (0, s.2) []
  observe s := if h : s.1.val < 5 then coded.observe (⟨s.1, h⟩, s.2) else (.writing, s.2)
  terminal s := if h : s.1.val < 5 then coded.terminal (⟨s.1, h⟩, s.2) else true

def store (s : Fin 5 × Fin 5) : Fin 8 × Fin 5 := (s.1.castLE (by decide), s.2)

theorem stored_keeps : Preserves store coded stored where
  initial := rfl
  step := fun s i => by simp [stored, store]; rfl
  observe := fun s => by simp [stored, store]
  terminal := fun s => by simp [stored, store]

theorem law_fails : ¬ stored.Holds EndRefuses := fun h =>
  absurd (h (7, 0) .seal rfl) (by decide)

theorem law_of_runs (reached : stored.Reached t) (i : Input) :
    EndRefuses (stored.observe t) (stored.terminal t) i ((stored.step t i).onto stored.observe) :=
  stored_keeps.holds_of_runs end_refuses_coded t reached i

end Flick.Representation.Upload
