import Formal.Simulation.Upload

/-!
# The faults that the simulation finds

Each fault of `Shop.Model` has a run that no run of the machine shows, so no
relation at all makes it follow (`no_relation`). `silentRetry` does follow,
step by step, and hides for ever: only the number that hidden steps make
smaller (`measured`) tells it from the uploader without a fault.
-/

namespace Flick.Simulation.Upload

/-! ## The faults -/

/-- The run of some actions, with what is seen of it. -/
def play (c : Code) (d : Disk) : World → List Action → Option (List Seen × World)
  | s, [] => some ([], s)
  | s, a :: as => do
    let (o, s') ← s.act c d a
    let (os, s'') ← play c d s' as
    some (o.toList ++ os, s'')

theorem play_run {c : Code} {d : Disk} : ∀ {as : List Action} {s s' : World} {os : List Seen},
    play c d s as = some (os, s') → (uploader c d).Run s os s'
  | [], s, s', os, h => by
    simp only [play, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl s
  | a :: as, s, s', os, h => by
    simp only [play, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨o, s₁⟩, ha, ⟨os', s₂⟩, hp, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases o with
    | none => exact .hidden ⟨a, ha⟩ (play_run hp)
    | some o => exact .seen ⟨a, ha⟩ (play_run hp)

/-- The machine beside what was seen. -/
def accept : Ideal → List Seen → Option Ideal
  | t, [] => some t
  | t, o :: os => (t.follow o).bind (accept · os)

theorem accept_run {t t' : Ideal} {os : List Seen} (h : machine.Run t os t') :
    accept t os = some t' := by
  induction h with
  | refl => rfl
  | step hs _ ih => simp only [accept, show _ = some _ from hs, Option.bind_some, ih]

/-- **A run that the machine does not have refutes every relation at once**,
not only the one that somebody thought of. -/
theorem no_relation {c : Code} {d : Disk} (as : List Action)
    (h : ((play c d {} as).map fun r => accept {} r.1) = some none) :
    ¬ ∃ R, Simulates (uploader c d) machine R := by
  rintro ⟨R, hR⟩
  cases hp : play c d {} as with
  | none => simp [hp] at h
  | some r =>
    obtain ⟨t, t', ht, hr, _⟩ := hR.traces (rfl : ({} : World) = {}) (play_run (s' := r.2) (os := r.1) hp)
    obtain rfl : t = {} := ht
    simp [hp, accept_run hr] at h

/-- The file is on its way, and the uploader gave up waiting. -/
def lost : List Action := [.ask (.append 2), .ask .seal, .ask .publish, .start 0, .timeout]

/-- A disk that does a rename after the uploader looked and saw no file. -/
theorem late_rename : ¬ ∃ R, Simulates (uploader .right .plain) machine R :=
  no_relation (lost ++ [.look, .move 0]) (by decide)

/-- A disk that says so before the rename took place. -/
theorem early_answer : ¬ ∃ R, Simulates (uploader .right .eager) machine R :=
  no_relation [.ask (.append 2), .ask .seal, .ask .publish, .start 0, .answer 0] (by decide)

/-- An answer to a rename that it gave up on counts as one to the next. -/
theorem any_answer : ¬ ∃ R, Simulates (uploader .anyAnswer .fencing) machine R :=
  no_relation (lost ++ [.look, .ask .publish, .answer 1]) (by decide)

/-- An answer is taken for one to another rename. -/
theorem wrong_name : ¬ ∃ R, Simulates (uploader .wrongName .fencing) machine R :=
  no_relation [.ask (.append 2), .ask .seal, .ask .publish, .start 0, .miss 0, .answer 0] (by decide)

/-- A rename is asked for that the machine refuses. -/
theorem hasty_command : ¬ ∃ R, Simulates (uploader .hastyCommand .fencing) machine R :=
  no_relation (lost ++ [.ask .publish]) (by decide)

/-- The directory is removed twice. -/
theorem two_ends : ¬ ∃ R, Simulates (uploader .twoEnds .fencing) machine R :=
  no_relation [.leave, .leave] (by decide)

/-! ## The fault that no finite run shows -/

/-- The rename that takes too long, started again and again. -/
def again : Nat → World
  | 0 => {}
  | 1 => { written := 2 }
  | 2 => { written := 2, stage := .closed }
  | 3 => { written := 2, stage := .waiting, places := [.intended] }
  | n + 4 => { written := 2, stage := .waiting, places := [if n % 2 = 0 then .hanging else .intended] }

def told : Nat → Option Seen
  | 0 => some (.asked (.append 2) true [])
  | 1 => some (.asked .seal true [])
  | 2 => some (.asked .publish true [.audit, .commit 2])
  | _ => none

/-- Step by step it follows the machine like the uploader without a fault, so
no check of finite runs finds it. -/
theorem silent_retry_follows : Simulates (uploader .silentRetry .fencing) machine Related where
  init := follows.init
  hidden s t s' := by
    rintro h ⟨a, ha⟩
    cases a with
    | timeout =>
      simp only [World.act] at ha
      split at ha <;> simp at ha
      obtain ⟨rfl, hok⟩ := h
      subst ha
      split
      · rename_i hp
        exact ⟨(project_put ..).symm, hok.put hp (by decide) fun _ _ => by decide⟩
      · exact ⟨rfl, hok⟩
    | ask a => exact follows.hidden _ _ _ h ⟨.ask a, by cases a <;> exact ha⟩
    | start i => exact follows.hidden _ _ _ h ⟨.start i, ha⟩
    | move i => exact follows.hidden _ _ _ h ⟨.move i, ha⟩
    | miss i => exact follows.hidden _ _ _ h ⟨.miss i, ha⟩
    | answer i => exact follows.hidden _ _ _ h ⟨.answer i, ha⟩
    | look => exact follows.hidden _ _ _ h ⟨.look, ha⟩
    | leave => simp [World.act] at ha
  seen s t o s' := by
    rintro h ⟨a, ha⟩
    cases a with
    | timeout => simp only [World.act] at ha; split at ha <;> simp at ha
    | ask a => exact follows.seen _ _ _ _ h ⟨.ask a, by cases a <;> exact ha⟩
    | start i => exact follows.seen _ _ _ _ h ⟨.start i, ha⟩
    | move i => exact follows.seen _ _ _ _ h ⟨.move i, ha⟩
    | miss i => exact follows.seen _ _ _ _ h ⟨.miss i, ha⟩
    | answer i => exact follows.seen _ _ _ _ h ⟨.answer i, ha⟩
    | look => exact follows.seen _ _ _ _ h ⟨.look, ha⟩
    | leave => exact follows.seen _ _ _ _ h ⟨.leave, by simpa [World.act] using ha⟩

/-- **A retry that nobody is told of may go on for ever.** -/
theorem silent_retry (d : Disk) :
    (uploader .silentRetry d).Forever again told ∧ ¬ Goes told ∧
      ∀ m, ¬ (uploader .silentRetry d).Measured m := by
  have hr : (uploader .silentRetry d).Forever again told := by
    refine ⟨rfl, fun n => ?_⟩
    match n with
    | 0 => exact ⟨.ask (.append 2), rfl⟩
    | 1 => exact ⟨.ask .seal, rfl⟩
    | 2 => exact ⟨.ask .publish, rfl⟩
    | 3 => exact ⟨.start 0, rfl⟩
    | n + 4 =>
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · exact ⟨.timeout, by
          simp [World.act, again, told, World.put, h, show (n + 1) % 2 = 1 by omega]⟩
      · exact ⟨.start 0, by
          simp [World.act, again, told, World.put, h, show (n + 1) % 2 = 0 by omega]⟩
  have hg : ¬ Goes told := by
    intro h
    obtain ⟨k, hk, hl⟩ := h 3
    match k with
    | 0 | 1 | 2 => omega
    | k + 3 => exact hl rfl
  exact ⟨hr, hg, fun m hm => hg (seen_again hm hr)⟩

end Flick.Simulation.Upload
