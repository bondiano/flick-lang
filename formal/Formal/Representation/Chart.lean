import Formal.Simulation

/-!
# A chart and its flat table

A turn of a chart takes an event from outside and then does everything that was
raised inside, one after another. Its table has only the turn: where it ends and
what was sent. Between two turns the two can have the same states
(`cubical/src/Flick/Chart.agda`). Within a turn many states of the chart stand
beside one of the table, and the leaf does not tell which of them it is. So here
is a simulation with steps that nobody sees.

- `Flat.follows`: what the chart shows, the table shows.
- `Flat.back`, `Flat.runs`: and the other way, from a state between two turns.
- `settles`: a weight of events that gets smaller bounds the hidden steps.
- `strong_fairness_stays`: within a turn the chart can take nothing from
  outside, so weak fairness says less of it than of the table.

`Editor.lean` has a chart for which all this holds, one that raises for ever,
and a run that is fair to the chart and not to the table.
-/

namespace Flick.Representation.Chart

open Flick.Simulation

/-- Where a rule goes, what it raises and what it sends. -/
abbrev Move (L I C : Type) := Option (L × List I × List C)

structure Chart (L E I C : Type) where
  start : L
  external : L → E → Move L I C
  internal : L → I → Move L I C

/-- Between two turns, or in one: what waits, and what was sent so far. -/
inductive State (L E I C : Type) where
  | idle (leaf : L)
  | busy (ask : E) (leaf : L) (queue : List I) (sent : List C)

/-- What is seen of a turn: the event, and the commands or a refusal. -/
abbrev Shown (E C : Type) := E × Option (List C)

inductive Chart.Step (c : Chart L E I C) : State L E I C → Option (Shown E C) → State L E I C → Prop
  | refuse : c.external a e = none → c.Step (.idle a) (some (e, none)) (.idle a)
  | take {raised : List I} {sent : List C} : c.external a e = some (b, raised, sent) → c.Step (.idle a) none (.busy e b raised sent)
  | go {raised rest : List I} {sent more : List C} : c.internal a i = some (b, raised, more) →
      c.Step (.busy e a (i :: rest) sent) none (.busy e b (rest ++ raised) (sent ++ more))
  | done {sent : List C} : c.Step (.busy e a [] sent) (some (e, some sent)) (.idle a)

def Chart.machine (c : Chart L E I C) : Machine (State L E I C) (Shown E C) where
  init s := s = .idle c.start
  step := c.Step

/-- A table: where a turn ends and what it sends. -/
abbrev Table (L E C : Type) := L → E → Option (L × List C)

def model (start : L) (table : Table L E C) : Model L (Shown E C) where
  init t := t = start
  step t o t' := match table t o.1 with
    | some (b, sent) => o.2 = some sent ∧ t' = b
    | none => o.2 = none ∧ t' = t

/-- From here the turn ends so. -/
inductive Chart.Ends (c : Chart L E I C) : L → List I → List C → L → List C → Prop
  | stop {sent : List C} : c.Ends a [] sent a sent
  | go {raised rest : List I} {sent more all : List C} : c.internal a i = some (b, raised, more) →
      c.Ends b (rest ++ raised) (sent ++ more) z all →
      c.Ends a (i :: rest) sent z all

variable {table : Table L E C} {queue : List I} {sent all : List C} {ask : E}

/-- The table has the turns of the chart. -/
structure Flat (c : Chart L E I C) (table : Table L E C) : Prop where
  refused : ∀ a e, c.external a e = none → table a e = none
  taken : ∀ a e b raised sent, c.external a e = some (b, raised, sent) →
    ∃ z all, table a e = some (z, all) ∧ c.Ends b raised sent z all

/-- A state within a turn stands beside the leaf that the turn began at. -/
def Beside (c : Chart L E I C) (table : Table L E C) : State L E I C → L → Prop
  | .idle a, t => a = t
  | .busy e a queue sent, t => ∃ z all, table t e = some (z, all) ∧ c.Ends a queue sent z all

theorem Flat.follows {c : Chart L E I C} (f : Flat c table) :
    Simulates c.machine (model c.start table) (Beside c table) where
  init := fun s h => ⟨_, rfl, by cases h; rfl⟩
  hidden := by
    intro s t s' h step
    cases step with
    | take went => cases h; exact f.taken _ _ _ _ _ went
    | go went =>
      obtain ⟨z, all, at_t, ends⟩ := h
      cases ends with
      | go went' ends => rw [went] at went'; cases went'; exact ⟨z, all, at_t, ends⟩
  seen := by
    intro s t o s' h step
    cases step with
    | refuse none => cases h; exact ⟨_, by simp [model, f.refused _ _ none], rfl⟩
    | done =>
      obtain ⟨z, all, at_t, ends⟩ := h
      cases ends
      exact ⟨_, by simp [model, at_t], rfl⟩

theorem Chart.Ends.run {c : Chart L E I C} (h : c.Ends a queue sent z all) (e : E) :
    c.machine.Run (.busy e a queue sent) [(e, some all)] (.idle z) := by
  induction h with
  | stop => exact .seen .done (.refl _)
  | go went _ ih => exact .hidden (.go went) ih

/-- Each row of the table is a turn of the chart. -/
theorem Flat.back {c : Chart L E I C} (f : Flat c table) (h : (model c.start table).step t o t') :
    c.machine.Run (.idle t) [o] (.idle t') := by
  obtain ⟨e, shown⟩ := o
  cases went : c.external t e with
  | none =>
    simp only [model, f.refused _ _ went] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .seen (.refuse went) (.refl _)
  | some move =>
    obtain ⟨b, raised, sent⟩ := move
    obtain ⟨z, all, row, ends⟩ := f.taken _ _ _ _ _ went
    simp only [model, row] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .hidden (.take went) (ends.run e)

theorem append {C : Machine S O} {os more : List O} (h : C.Run s os s') (next : C.Run s' more s'') :
    C.Run s (os ++ more) s'' := by
  induction h with
  | refl => exact next
  | hidden step _ ih => exact .hidden step (ih next)
  | seen step _ ih => exact .seen step (ih next)

/-- So each run of the table is one of the chart. -/
theorem Flat.runs {c : Chart L E I C} (f : Flat c table) {os : List (Shown E C)}
    (h : (model c.start table).Run t os t') : c.machine.Run (.idle t) os (.idle t') := by
  induction h with
  | refl => exact .refl _
  | step row _ ih => exact append (f.back row) ih

/-! ## Progress -/

def weigh (w : I → Nat) : List I → Nat
  | [] => 0
  | i :: rest => w i + weigh w rest

theorem weigh_append (w : I → Nat) (xs ys : List I) : weigh w (xs ++ ys) = weigh w xs + weigh w ys := by
  induction xs with
  | nil => simp [weigh]
  | cons x xs ih => simp [weigh, ih, Nat.add_assoc]

def left (w : I → Nat) (most : Nat) : State L E I C → Nat
  | .idle _ => most + 1
  | .busy _ _ queue _ => weigh w queue

/-- Each event raises less than its own weight, and one from outside at most
`most`: then a turn ends. -/
theorem settles {c : Chart L E I C} {w : I → Nat} {most : Nat}
    (outside : ∀ a e b raised sent, c.external a e = some (b, raised, sent) → weigh w raised ≤ most)
    (inside : ∀ a i b raised sent, c.internal a i = some (b, raised, sent) → weigh w raised < w i) :
    c.machine.Measured (left w most) := by
  intro s s' step
  cases step with
  | take went => exact Nat.lt_succ_of_le (outside _ _ _ _ _ went)
  | go went =>
    have := inside _ _ _ _ _ went
    simp only [left, weigh, weigh_append]; omega

/-! ## Fairness -/

/-- What can be taken again and again is taken again and again. -/
def StronglyFair (can : Nat → Prop) (K : O → Prop) (l : Nat → Option O) : Prop :=
  (∀ n, ∃ k, n ≤ k ∧ can k) → ∀ n, ∃ k, n ≤ k ∧ ∃ o, l k = some o ∧ K o

/-- An event that is taken here. Within a turn none is. -/
def can (c : Chart L E I C) (ask : E) : State L E I C → Prop
  | .idle a => c.external a ask ≠ none
  | .busy .. => False

/-- Strong fairness of the chart is weak fairness of the table. -/
theorem strong_fairness_stays {c : Chart L E I C} (f : Flat c table) {m : State L E I C → Nat}
    (hm : c.machine.Measured m) {s : Nat → State L E I C} {t : Nat → L} {l : Nat → Option (Shown E C)}
    (run : c.machine.Forever s l) (beside : ∀ n, Beside c table (s n) (t n))
    {K : Shown E C → Prop} (fair : StronglyFair (fun n => can c ask (s n)) K l) :
    Fair (fun n => table (t n) ask ≠ none) K l := by
  intro n
  by_cases off : ∃ k, n ≤ k ∧ ¬ table (t k) ask ≠ none
  · obtain ⟨k, hk, h⟩ := off; exact ⟨k, hk, .inl h⟩
  · have on : ∀ k, n ≤ k → table (t k) ask ≠ none := fun k hk h => off ⟨k, hk, fun h' => h' h⟩
    obtain ⟨k, hk, h⟩ := fair (fun j => by
      obtain ⟨k, hk, shown⟩ := seen_again hm run (max j n)
      refine ⟨k + 1, by omega, ?_⟩
      show can c ask (s (k + 1))
      have step := run.step k
      have here := beside (k + 1)
      have row := on (k + 1) (by omega)
      cases hl : l k with
      | none => exact absurd hl shown
      | some o =>
        rw [hl] at step
        generalize s (k + 1) = after, s k = before at step here ⊢
        cases step <;> (cases here; exact fun none => row (f.refused _ _ none))) n
    exact ⟨k, hk, .inr h⟩

end Flick.Representation.Chart
