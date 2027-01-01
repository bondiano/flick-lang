import Formal.Representation.Chart

/-! # The chart `Editor` of `tests/run/machine/editor.fl` -/

namespace Flick.Representation.Editor

open Flick.Simulation Flick.Representation.Chart

inductive Leaf where
  | dirty | closed
  deriving DecidableEq

inductive Ask where
  | close (force : Bool)
  | refresh
  deriving DecidableEq

inductive Inside where
  | save | notify
  deriving DecidableEq

inductive Command where
  | stop | flush | start | saved | notified
  deriving DecidableEq

def entry : Leaf → List Command
  | .dirty => [.start]
  | .closed => []

def exit : Leaf → List Command
  | .dirty => [.stop]
  | .closed => []

/-- Leave, do the work of the rule, enter. -/
def across (a b : Leaf) (work : List Command) : Move Leaf Inside Command :=
  some (b, [], exit a ++ work ++ entry b)

def inner : Leaf → Ask → Move Leaf Inside Command
  | .dirty, .close true => across .dirty .closed []
  | .dirty, .refresh => across .dirty .dirty [.flush]
  | _, _ => none

def outer : Leaf → Ask → Move Leaf Inside Command
  | .dirty, .close _ => some (.dirty, [.save, .notify], [])
  | _, _ => none

def editor : Chart Leaf Ask Inside Command where
  start := .dirty
  external a e := (inner a e).or (outer a e)
  internal
    | .dirty, .save => some (.dirty, [], [.saved])
    | .dirty, .notify => some (.dirty, [], [.notified])
    | .closed, _ => none

def table : Table Leaf Ask Command
  | .dirty, .close false => some (.dirty, [.saved, .notified])
  | .dirty, .close true => some (.closed, [.stop])
  | .dirty, .refresh => some (.dirty, [.stop, .flush, .start])
  | .closed, _ => none

theorem flat : Flat editor table where
  refused := by
    intro a e h
    cases a <;> rcases e with (_ | _) | _ <;> first | rfl | exact absurd h (by decide)
  taken := by
    intro a e b raised sent h
    cases a
    · cases e with
      | close force =>
        cases force <;> cases h
        · exact ⟨_, _, rfl, .go rfl (.go rfl .stop)⟩
        · exact ⟨_, _, rfl, .stop⟩
      | refresh => cases h; exact ⟨_, _, rfl, .stop⟩
    · cases e <;> cases h

/-- At most two events are raised, and none raises another. -/
theorem measured : editor.machine.Measured (left (fun _ => 1) 2) := by
  apply settles
  · intro a e b raised sent h
    cases a <;> rcases e with (_ | _) | _ <;> cases h <;> decide
  · intro a i b raised sent h
    cases a <;> cases i <;> cases h <;> decide

/-- So every run that goes on comes to its next turn, again and again. -/
theorem goes_on (run : editor.machine.Forever s l) : Goes l := seen_again measured run

/-- The run of the test, as the chart takes it. -/
theorem printed : editor.machine.Run (.idle .dirty)
    [(.close false, some [.saved, .notified]), (.refresh, some [.stop, .flush, .start]),
      (.close true, some [.stop]), (.refresh, none)] (.idle .closed) :=
  flat.runs <| .step ⟨rfl, rfl⟩ <| .step ⟨rfl, rfl⟩ <| .step ⟨rfl, rfl⟩ <| .step ⟨rfl, rfl⟩ <| .refl _

/-! ## The leaf is not enough within a turn -/

/-- Two states at one leaf, of which one still has something to send. -/
theorem same_leaf_other_future :
    editor.Ends .dirty [.save] [] .dirty [.saved] ∧ ¬ editor.Ends .dirty [] [] .dirty [.saved] :=
  ⟨.go rfl .stop, nofun⟩

/-! ## Wrong tables -/

/-- A table that answers an event in another way has no relation to the chart. -/
theorem no_relation {wrong : Table Leaf Ask Command} (e : Ask) (z : Leaf) (all : List Command)
    (right : table .dirty e = some (z, all)) (other : ∀ b, wrong .dirty e ≠ some (b, all))
    (R : State Leaf Ask Inside Command → Leaf → Prop) :
    ¬ Simulates editor.machine (model .dirty wrong) R := by
  intro h
  have run := flat.back (t := .dirty) (o := (e, some all)) (t' := z) (by simp [model, right])
  obtain ⟨t, t', start, run, _⟩ := h.traces rfl run
  cases run with
  | step first _ =>
    simp only [model] at start first
    subst start
    cases w : wrong .dirty e with
    | none => simp [w] at first
    | some row =>
      obtain ⟨b, sent⟩ := row
      simp only [w, Option.some.injEq] at first
      exact other b (by rw [w, first.1])

def noExit : Table Leaf Ask Command
  | .dirty, .refresh => some (.dirty, [.flush, .start])
  | a, e => table a e

def outerFirst : Table Leaf Ask Command
  | .dirty, .close true => some (.dirty, [.saved, .notified])
  | a, e => table a e

def newestFirst : Table Leaf Ask Command
  | .dirty, .close false => some (.dirty, [.notified, .saved])
  | a, e => table a e

theorem no_exit : ¬ Simulates editor.machine (model .dirty noExit) R :=
  no_relation .refresh .dirty _ rfl (by intro b; cases b <;> decide) R

theorem outer_first : ¬ Simulates editor.machine (model .dirty outerFirst) R :=
  no_relation (.close true) .closed _ rfl (by intro b; cases b <;> decide) R

theorem newest_first : ¬ Simulates editor.machine (model .dirty newestFirst) R :=
  no_relation (.close false) .dirty _ rfl (by intro b; cases b <;> decide) R

/-! ## A chart that raises for ever -/

def again : Chart Leaf Ask Inside Command :=
  { editor with
    external := fun a e => if a = .dirty ∧ e = .close false then some (.dirty, [.save], []) else editor.external a e
    internal := fun _ _ => some (.dirty, [.save], []) }

/-- Everything that it shows is in the table. -/
theorem again_follows : Simulates again.machine (model .dirty table)
    (fun s t => match s with
      | .idle a => a = t
      | .busy e a queue sent => queue = [.save] ∨ queue = [] ∧ table t e = some (a, sent)) where
  init := fun s h => ⟨_, rfl, by cases h; rfl⟩
  hidden := by
    intro s t s' h step
    cases step with
    | @take a e b raised sent went =>
      cases h
      cases t <;> rcases e with (_ | _) | _ <;>
        simp [again, editor, inner, outer, across, entry, exit] at went <;>
        (obtain ⟨rfl, rfl, rfl⟩ := went; simp [table])
    | go went =>
      cases went
      rcases h with h | h
      · cases h; exact .inl rfl
      · cases h.1
  seen := by
    intro s t o s' h step
    cases step with
    | @refuse a e none =>
      cases h
      cases t <;> rcases e with (_ | _) | _ <;>
        simp [again, editor, inner, outer, across] at none <;> exact ⟨_, by simp [model, table], rfl⟩
    | done =>
      rcases h with h | ⟨_, h⟩
      · cases h
      · exact ⟨_, by simp [model, h], rfl⟩

/-- And after one event it never shows anything again, so no number gets smaller
with its hidden steps. What the table promises for later is not promised here. -/
theorem again_for_ever :
    (∃ s l, again.machine.Forever s l ∧ ¬ Goes l) ∧ ∀ m, ¬ again.machine.Measured m := by
  have run : ∃ s l, again.machine.Forever s l ∧ ¬ Goes l :=
    ⟨fun n => match n with
        | 0 => .idle .dirty
        | _ + 1 => .busy (.close false) .dirty [.save] [],
      fun _ => none,
      ⟨rfl, fun n => match n with
        | 0 => .take rfl
        | _ + 1 => .go rfl⟩,
      fun h => by obtain ⟨_, _, hk⟩ := h 0; exact hk rfl⟩
  exact ⟨run, fun m hm => by obtain ⟨s, l, h, stuck⟩ := run; exact stuck (seen_again hm h)⟩

/-! ## Fairness -/

/-- The user refreshes for ever, and closes at no time. Every other state is
within a turn, where closing cannot be taken, so the chart is weakly fair to
closing. The table could close at any time, and is not. -/
theorem fairness_is_lost :
    ∃ (s : Nat → State Leaf Ask Inside Command) (l : Nat → Option (Shown Ask Command)) (t : Nat → Leaf),
      editor.machine.Forever s l ∧ (∀ n, Beside editor table (s n) (t n)) ∧
      Fair (fun n => can editor (.close true) (s n)) (fun o => o.1 = .close true) l ∧
      ¬ Fair (fun n => table (t n) (.close true) ≠ none) (fun o => o.1 = .close true) l := by
  refine ⟨fun n => if n % 2 = 0 then .idle .dirty else .busy .refresh .dirty [] [.stop, .flush, .start],
    fun n => if n % 2 = 0 then none else some (.refresh, some [.stop, .flush, .start]),
    fun _ => .dirty, ⟨rfl, fun n => ?_⟩, fun n => ?_, fun n => ?_, fun h => ?_⟩
  · by_cases even : n % 2 = 0
    · simp only [even, show (n + 1) % 2 ≠ 0 by omega, ite_true, ite_false]; exact .take rfl
    · simp only [even, show (n + 1) % 2 = 0 by omega, ite_true, ite_false]; exact .done
  · by_cases even : n % 2 = 0
    · simp only [even, ite_true]; rfl
    · simp only [even, ite_false]; exact ⟨_, _, rfl, .stop⟩
  · refine ⟨2 * n + 1, by omega, .inl ?_⟩
    simp only [show (2 * n + 1) % 2 ≠ 0 by omega, ite_false]; exact id
  · obtain ⟨k, _, off | ⟨o, shown, closing⟩⟩ := h 0
    · exact off nofun
    · by_cases even : k % 2 = 0 <;> simp [even] at shown
      subst shown; cases closing

end Flick.Representation.Editor
