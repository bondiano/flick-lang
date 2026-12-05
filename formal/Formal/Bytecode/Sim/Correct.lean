import Formal.Bytecode.Sim.Step
import Formal.Bytecode.Run

/-!
# The translation is correct

From related states the memory program and its translation make the same host
requests, get the same responses, and reach related states; in particular they
halt with the same outcome, heap, globals, owners and finalizer log. A program
started by calling a function from a state without frames, continuations or
fibers starts in related states on both machines.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram}

theorem StateRel.world {s b : State} (h : StateRel p bp s b) : b.world = s.world := by
  rw [h.outside.eq]

theorem StateRel.halted_iff {s b : State} (h : StateRel p bp s b) (o : Outcome) :
    s.mode = .halted o ↔ b.mode = .halted o := by
  have hm := h.2.1
  cases hs : s.mode <;> cases hb : b.mode <;> rw [hs, hb] at hm <;>
    simp only [ModeRel] at hm <;> (try exact hm.elim) <;> simp
  subst hm; rfl

theorem StateRel.terminal_iff {s b : State} (h : StateRel p bp s b) :
    s.isTerminal ↔ b.isTerminal := by
  simp only [State.isTerminal]
  exact exists_congr fun o => h.halted_iff o

/-- Every run of the memory program is matched by a run of its translation
with the same host trace, ending in a related state. -/
theorem run_forward (htr : translate p = .ok bp) {oracle : HostOracle} {s s' : State}
    {tr : List HostEvent} (hrun : Run (stepPure p) oracle s tr s') :
    ∀ {b : State}, StateRel p bp s b → ∃ b', Run (stepByte bp) oracle b tr b' ∧ StateRel p bp s' b' := by
  induction hrun with
  | refl s => intro b h; exact ⟨b, .refl b, h⟩
  | pure hnt hs _ ih =>
      intro b h
      have hact := step_rel htr h
      rw [hs] at hact
      cases hb : stepByte bp b <;> rw [hb] at hact <;> simp only [ActRel] at hact
      obtain ⟨b', hrun', hrel⟩ := ih hact
      exact ⟨b', .pure (fun ht => hnt (h.terminal_iff.mpr ht)) hb hrun', hrel⟩
  | host hnt hs ho _ ih =>
      intro b h
      have hact := step_rel htr h
      rw [hs] at hact
      cases hb : stepByte bp b <;> rw [hb] at hact <;> simp only [ActRel] at hact
      obtain ⟨rfl, hk⟩ := hact
      obtain ⟨b', hrun', hrel⟩ := ih (hk _ _)
      exact ⟨b', .host (fun ht => hnt (h.terminal_iff.mpr ht)) hb (by rw [h.world]; exact ho) hrun',
        hrel⟩

/-- Every run of the translation is matched by a run of the memory program
with the same host trace, ending in a related state. -/
theorem run_backward (htr : translate p = .ok bp) {oracle : HostOracle} {b b' : State}
    {tr : List HostEvent} (hrun : Run (stepByte bp) oracle b tr b') :
    ∀ {s : State}, StateRel p bp s b → ∃ s', Run (stepPure p) oracle s tr s' ∧ StateRel p bp s' b' := by
  induction hrun with
  | refl b => intro s h; exact ⟨s, .refl s, h⟩
  | pure hnt hb _ ih =>
      intro s h
      have hact := step_rel htr h
      rw [hb] at hact
      cases hs : stepPure p s <;> rw [hs] at hact <;> simp only [ActRel] at hact
      obtain ⟨s', hrun', hrel⟩ := ih hact
      exact ⟨s', .pure (fun ht => hnt (h.terminal_iff.mp ht)) hs hrun', hrel⟩
  | host hnt hb ho _ ih =>
      intro s h
      have hact := step_rel htr h
      rw [hb] at hact
      cases hs : stepPure p s <;> rw [hs] at hact <;> simp only [ActRel] at hact
      obtain ⟨rfl, hk⟩ := hact
      obtain ⟨s', hrun', hrel⟩ := ih (hk _ _)
      exact ⟨s', .host (fun ht => hnt (h.terminal_iff.mp ht)) hs (by rw [← h.world]; exact ho) hrun',
        hrel⟩

/-- Start a program by calling function `code` with `args` from `s`, without
frames, continuations or fibers. -/
def start (prog : Program) (s : State) (code : CodeId) (args : List Val) : Option State :=
  pushCallFrame prog { s with frames := [], continuations := [], fibers := [] } code args .top

theorem start_rel (htr : translate p = .ok bp) (s : State) (code : CodeId) (args : List Val) :
    OptRel (StateRel p bp) (start p s code args) (start bp.shell s code args) := by
  unfold start
  exact pushCallFrame_rel htr (s := { s with frames := [], continuations := [], fibers := [] })
    (b := { s with frames := [], continuations := [], fibers := [] }) (aw := none)
    ⟨rfl, .nil, .nil⟩ trivial ⟨rfl, rfl⟩ code args

/-- The translation of a memory program is correct: if the translation
succeeds and the memory program starts by calling `code` with `args`, its
translation starts too, and for every host oracle the two runs have the same
host traces and halt with the same outcomes. -/
theorem translate_correct (htr : translate p = .ok bp) {s m : State} {code : CodeId}
    {args : List Val} (hm : start p s code args = some m) :
    ∃ b, start bp.shell s code args = some b ∧ ∀ (oracle : HostOracle) (tr : List HostEvent)
      (o : Outcome), (∃ m', Run (stepPure p) oracle m tr m' ∧ m'.mode = .halted o) ↔
        (∃ b', Run (stepByte bp) oracle b tr b' ∧ b'.mode = .halted o) := by
  have hs := start_rel htr s code args
  rw [hm] at hs
  cases hb : start bp.shell s code args with
  | none => rw [hb] at hs; exact hs.elim
  | some b =>
      rw [hb] at hs
      refine ⟨b, rfl, fun oracle tr o => ⟨?_, ?_⟩⟩
      · rintro ⟨m', hrun, hh⟩
        obtain ⟨b', hrun', hrel⟩ := run_forward htr hrun hs
        exact ⟨b', hrun', (hrel.halted_iff o).mp hh⟩
      · rintro ⟨b', hrun, hh⟩
        obtain ⟨m', hrun', hrel⟩ := run_backward htr hrun hs
        exact ⟨m', hrun', (hrel.halted_iff o).mpr hh⟩

end Flick.Bytecode
