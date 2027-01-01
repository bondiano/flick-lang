/-!
# A program that follows a model, step by step

A program takes steps that others see, each with an observation, and steps
that nobody sees. A model takes only steps that are seen. `Simulates R` says
that `R` relates the two: every step that is seen is one of the model with the
same observation, and a hidden step leaves the model where it is.

- `traces`: what is seen of the program in a finite run is a run of the
  model, so what holds in every state of the model holds of the program.
- `traces` says nothing of what the program will do. `hidden_for_ever` is a
  program that follows every model and shows nothing: the same finite runs,
  and no progress.
- `seen_again`: where each hidden step makes a number smaller, a run that goes
  on shows something again and again. `leads_to` then takes a promise of the
  model over to the program, with the fairness that the promise asks for:
  `fair_of` gives the model its fairness from that of the program where the
  program can do what the model can.

Nothing here is about a compiled program. That the steps of a program are
those of a `Machine` is an assumption of whoever writes them down
(`docs/formal/adapter-simulation.md`).
-/

namespace Flick.Simulation

/-- Steps with what others see of them; `none` is a step that nobody sees. -/
structure Machine (S O : Type) where
  init : S → Prop
  step : S → Option O → S → Prop

/-- A model: every step of it is seen. -/
structure Model (T O : Type) where
  init : T → Prop
  step : T → O → T → Prop

/-- `R` relates the states of the program to those of the model. -/
structure Simulates (C : Machine S O) (A : Model T O) (R : S → T → Prop) : Prop where
  init : ∀ s, C.init s → ∃ t, A.init t ∧ R s t
  hidden : ∀ s t s', R s t → C.step s none s' → R s' t
  seen : ∀ s t o s', R s t → C.step s (some o) s' → ∃ t', A.step t o t' ∧ R s' t'

/-! ## Finite runs -/

/-- A run of the program with what is seen of it, the first first. -/
inductive Machine.Run (C : Machine S O) : S → List O → S → Prop
  | refl (s) : C.Run s [] s
  | hidden {os : List O} : C.step s none s' → C.Run s' os s'' → C.Run s os s''
  | seen {os : List O} : C.step s (some o) s' → C.Run s' os s'' → C.Run s (o :: os) s''

inductive Model.Run (A : Model T O) : T → List O → T → Prop
  | refl (t) : A.Run t [] t
  | step {os : List O} : A.step t o t' → A.Run t' os t'' → A.Run t (o :: os) t''

theorem Simulates.run {C : Machine S O} {A : Model T O} {R : S → T → Prop}
    (h : Simulates C A R) {s s' : S} {os : List O} (hr : C.Run s os s') :
    ∀ t, R s t → ∃ t', A.Run t os t' ∧ R s' t' := by
  induction hr with
  | refl s => exact fun t ht => ⟨t, .refl t, ht⟩
  | hidden hs _ ih => exact fun t ht => ih t (h.hidden _ _ _ ht hs)
  | seen hs _ ih =>
    intro t ht
    obtain ⟨t₁, hm, ht₁⟩ := h.seen _ _ _ _ ht hs
    obtain ⟨t', hr, ht'⟩ := ih t₁ ht₁
    exact ⟨t', .step hm hr, ht'⟩

/-- What is seen of the program is a run of the model. -/
theorem Simulates.traces {C : Machine S O} {A : Model T O} {R : S → T → Prop}
    (h : Simulates C A R) {s s' : S} {os : List O} (hi : C.init s) (hr : C.Run s os s') :
    ∃ t t', A.init t ∧ A.Run t os t' ∧ R s' t' := by
  obtain ⟨t, ht, hst⟩ := h.init s hi
  obtain ⟨t', hr', hst'⟩ := h.run hr t hst
  exact ⟨t, t', ht, hr', hst'⟩

/-- What holds in every state the model reaches holds of the related state of
the program. -/
theorem Simulates.always {C : Machine S O} {A : Model T O} {R : S → T → Prop}
    (h : Simulates C A R) {P : T → Prop}
    (hP : ∀ t os t', A.init t → A.Run t os t' → P t') {s s' : S} {os : List O}
    (hi : C.init s) (hr : C.Run s os s') : ∃ t', R s' t' ∧ P t' := by
  obtain ⟨t, t', ht, hr', hst'⟩ := h.traces hi hr
  exact ⟨t', hst', hP t os t' ht hr'⟩

/-! ## Runs that go on -/

/-- A run that never ends: its states, and what is seen of each step. -/
structure Machine.Forever (C : Machine S O) (s : Nat → S) (l : Nat → Option O) : Prop where
  init : C.init (s 0)
  step : ∀ n, C.step (s n) (l n) (s (n + 1))

/-- The model beside such a run: it waits while nothing is seen. -/
structure Model.Beside (A : Model T O) (t : Nat → T) (l : Nat → Option O) : Prop where
  init : A.init (t 0)
  wait : ∀ n, l n = none → t (n + 1) = t n
  step : ∀ n o, l n = some o → A.step (t n) o (t (n + 1))

/-- Something is seen again and again. -/
def Goes (l : Nat → Option O) : Prop := ∀ n, ∃ k, n ≤ k ∧ l k ≠ none

theorem Simulates.beside {C : Machine S O} {A : Model T O} {R : S → T → Prop}
    (h : Simulates C A R) {s : Nat → S} {l : Nat → Option O} (hr : C.Forever s l) :
    ∃ t, A.Beside t l ∧ ∀ n, R (s n) (t n) := by
  obtain ⟨t₀, ht₀, hR₀⟩ := h.init _ hr.init
  -- the next state of the model, whatever was seen
  have next : ∀ n (t : { t : T // R (s n) t }), ∃ t' : { t : T // R (s (n + 1)) t },
      (l n = none → t'.1 = t.1) ∧ ∀ o, l n = some o → A.step t.1 o t'.1 := by
    intro n ⟨t, ht⟩
    have hs := hr.step n
    cases hl : l n with
    | none =>
      rw [hl] at hs
      exact ⟨⟨t, h.hidden _ _ _ ht hs⟩, fun _ => rfl, by simp⟩
    | some o =>
      rw [hl] at hs
      obtain ⟨t', hm, ht'⟩ := h.seen _ _ _ _ ht hs
      exact ⟨⟨t', ht'⟩, by simp, fun o' ho => by cases ho; exact hm⟩
  let run : ∀ n, { t : T // R (s n) t } :=
    fun n => Nat.rec ⟨t₀, hR₀⟩ (fun n t => (next n t).choose) n
  exact ⟨fun n => (run n).1,
    ⟨ht₀, fun n => (next n (run n)).choose_spec.1, fun n => (next n (run n)).choose_spec.2⟩,
    fun n => (run n).2⟩

/-- Each hidden step makes `m` smaller. -/
def Machine.Measured (C : Machine S O) (m : S → Nat) : Prop :=
  ∀ s s', C.step s none s' → m s' < m s

/-- A program with such a number does not hide for ever. -/
theorem seen_again {C : Machine S O} {m : S → Nat} (hm : C.Measured m) {s : Nat → S}
    {l : Nat → Option O} (hr : C.Forever s l) : Goes l := by
  intro n
  generalize hk : m (s n) = k
  induction k using Nat.strongRecOn generalizing n with
  | _ k ih =>
    cases hl : l n with
    | some o => exact ⟨n, Nat.le_refl n, by simp [hl]⟩
    | none =>
      have hs := hr.step n
      rw [hl] at hs
      obtain ⟨j, hj, hjl⟩ := ih _ (hk ▸ hm _ _ hs) (n + 1) rfl
      exact ⟨j, Nat.le_of_succ_le hj, hjl⟩

/-- Once `P` holds, `Q` holds at that time or later. -/
def LeadsTo (P Q : Nat → Prop) : Prop := ∀ n, P n → ∃ k, n ≤ k ∧ Q k

/-- Steps of the kind `K` are taken again and again, or again and again there
is none to take. -/
def Fair (can : Nat → Prop) (K : O → Prop) (l : Nat → Option O) : Prop :=
  ∀ n, ∃ k, n ≤ k ∧ (¬ can k ∨ ∃ o, l k = some o ∧ K o)

/-- The fairness of the program is one of the model, where the program can
take a step of this kind whenever the model can. -/
theorem fair_of {R : S → T → Prop} {canC : S → Prop} {canA : T → Prop} {K : O → Prop}
    (hcan : ∀ s t, R s t → canA t → canC s) {s : Nat → S} {t : Nat → T} {l : Nat → Option O}
    (hR : ∀ n, R (s n) (t n)) (hf : Fair (fun n => canC (s n)) K l) :
    Fair (fun n => canA (t n)) K l := by
  intro n
  obtain ⟨k, hk, h⟩ := hf n
  exact ⟨k, hk, h.imp (fun hn ha => hn (hcan _ _ (hR k) ha)) id⟩

/-- **A promise of the model is one of the program**, when hidden steps come to
an end and the program is as fair as the promise asks (`F`). -/
theorem Simulates.leads_to {C : Machine S O} {A : Model T O} {R : S → T → Prop}
    (h : Simulates C A R) {m : S → Nat} (hm : C.Measured m) {P Q : T → Prop}
    {F : (Nat → T) → (Nat → Option O) → Prop}
    (hA : ∀ t l, A.Beside t l → Goes l → F t l → LeadsTo (fun n => P (t n)) (fun n => Q (t n)))
    {s : Nat → S} {l : Nat → Option O} (hr : C.Forever s l)
    (hF : ∀ t : Nat → T, (∀ n, R (s n) (t n)) → F t l) :
    ∃ t : Nat → T, (∀ n, R (s n) (t n)) ∧ LeadsTo (fun n => P (t n)) (fun n => Q (t n)) := by
  obtain ⟨t, hb, hR⟩ := h.beside hr
  exact ⟨t, hR, hA t l hb (seen_again hm hr) (hF t hR)⟩

/-! ## Why finite runs are not enough -/

/-- A program that tries again for ever and tells nobody. -/
def silent (O : Type) : Machine Unit O where
  init _ := True
  step _ o _ := o = none

/-- It follows every model that can start. -/
theorem silent_simulates (A : Model T O) {t : T} (ht : A.init t) :
    Simulates (silent O) A (fun _ u => u = t) where
  init _ _ := ⟨t, ht, rfl⟩
  hidden _ _ _ h _ := h
  seen _ _ _ _ _ h := by simp [silent] at h

/-- And it has a run that never shows anything, so no number gets smaller. -/
theorem hidden_for_ever (O : Type) :
    (∃ s l, (silent O).Forever s l ∧ ¬ Goes l) ∧ ∀ m, ¬ (silent O).Measured m := by
  refine ⟨⟨fun _ => (), fun _ => none, ⟨trivial, fun _ => rfl⟩, ?_⟩, ?_⟩
  · intro h
    obtain ⟨_, _, hk⟩ := h 0
    exact hk rfl
  · intro m hm
    exact Nat.lt_irrefl _ (hm () () rfl)

end Flick.Simulation
