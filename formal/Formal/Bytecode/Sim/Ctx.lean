import Formal.Bytecode.Sim.Close

/-!
# Results of an operation on the running frame

An operation of the running frame takes its operands and then stores a value
in its binding, enters a call, unwinds, halts, asks the host, or yields to the
scheduler. On related stacks whose top frames await the operation's binding
and destination slot, each such result is related.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram}

theorem store_rel {s b : State} (ho : Outside p bp s b) (hm : s.mode = .running)
    (hm' : b.mode = .running) {f g : Frame} {rest grest : List Frame} {x : Local} {y : Nat}
    (hh : StackRel p bp (some (x, y)) (f :: rest) (g :: grest)) (v : Val) :
    StateRel p bp (storeTop s f rest x v) (storeTop b g grest y v) := by
  obtain ⟨hfg, aw', hd, hrest⟩ := hh
  refine ⟨by simpa [storeTop, State.core] using ho.1, ?_, by simpa [storeTop] using ho.2.1,
    by simpa [storeTop] using ho.2.2⟩
  simp only [storeTop, hm, hm', ModeRel]
  exact ⟨hfg.deliver v, aw', hd, hrest⟩

theorem halt_rel' {s b : State} (ho : Outside p bp s b) (o : Outcome) :
    StateRel p bp (s.halt o) (b.halt o) := halt_of ho o

theorem unwind_rel' {s b : State} (ho : Outside p bp s b) {aw : Option (Local × Nat)}
    (hs : StackRel p bp aw s.frames b.frames) (c : Cause) :
    StateRel p bp (s.enterUnwind c) (b.enterUnwind c) := mode_rel ho ⟨rfl, aw, hs⟩

theorem hostResp_rel {s b : State} (ho : Outside p bp s b) (hm : s.mode = .running)
    (hm' : b.mode = .running) {f g : Frame} {rest grest : List Frame} {x : Local} {y : Nat}
    (hh : StackRel p bp (some (x, y)) (f :: rest) (g :: grest)) (resp : HostResp) (w : HostWorld) :
    StateRel p bp (applyHostResp s f rest x resp w) (applyHostResp b g grest y resp w) := by
  have ho' : Outside p bp { s with world := w, frames := f :: rest }
      { b with world := w, frames := g :: grest } :=
    ho.of_eq (by core_tac ho) rfl rfl rfl rfl
  cases resp with
  | ok v => exact store_rel ho' hm hm' hh v
  | fail c => exact unwind_rel' ho' hh c
  | fault flt => exact halt_rel' ho' _

/-- Discharge `Outside` for states that update fields other than frames, mode,
continuations and fibers. -/
syntax "outside_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| outside_tac) =>
    `(tactic| exact Outside.of_eq ho (by core_tac ho) (by simp) (by simp) (by simp) (by simp))

end Flick.Bytecode

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem Outside.parts {p : Program} {bp : BProgram} {s b : State} (ho : Outside p bp s b) :
    ∃ fr m cs fs, b = { s with frames := fr, mode := m, continuations := cs, fibers := fs } :=
  ⟨_, _, _, _, ho.eq⟩

/-- Close an `Outside` goal whose bytecode state is the memory state with the
same updates and other frame-holding parts. -/
syntax "parts_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| parts_tac) =>
    `(tactic| exact ⟨by simp [State.core, State.setCell, State.setOwner, State.setLazy, State.setVar,
        State.setIter, State.setGlobal, State.removeAct, State.setCont],
      by simpa [State.setCell, State.setOwner, State.setLazy, State.setVar, State.setIter,
        State.setGlobal, State.removeAct] using ho.2.1,
      by simpa [State.setCell, State.setOwner, State.setLazy, State.setVar, State.setIter,
        State.setGlobal, State.removeAct] using ho.2.2⟩)

/-- Close a goal relating the results of the same operation on both machines:
halting, storing into the awaited binding, unwinding, applying a closure or
awaiting a task with a destination built from the binding, or asking the host. -/
syntax "rel_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| rel_tac) =>
    `(tactic| first
      | (refine halt_rel' ?_ _; parts_tac)
      | (refine store_rel ?_ (by first | simpa using hm | exact hm) rfl hh _; parts_tac)
      | (refine unwind_rel' ?_ hh _; parts_tac)
      | (refine ⟨trivial, fun resp w =>
          hostResp_rel ?_ (by first | simpa using hm | exact hm) rfl hh resp w⟩; parts_tac)
      | (refine applyClosureVal_rel htr ?_ hh (d := .bind x) (d' := .bind y) ⟨rfl, rfl⟩ _ _; parts_tac)
      | (refine applyClosureVal_rel htr ?_ hh (d := .modifyCell _ x) (d' := .modifyCell _ y)
          ⟨rfl, rfl⟩ _ _; parts_tac)
      | (refine applyClosureVal_rel htr ?_ hh (d := .closeScope _ _ (some x))
          (d' := .closeScope _ _ (some y)) ⟨rfl, rfl⟩ _ _; parts_tac)
      | (refine applyClosureVal_rel htr ?_ hh (d := .catch_ _ x) (d' := .catch_ _ y)
          ⟨rfl, rfl⟩ _ _; parts_tac)
      | (refine applyClosureVal_rel htr ?_ hh (d := .layerRun _ _ x) (d' := .layerRun _ _ y)
          ⟨rfl, rfl⟩ _ _; parts_tac)
      | (refine applyClosureVal_rel htr ?_ hh (d := .handle _ x) (d' := .handle _ y)
          ⟨rfl, rfl⟩ _ _; parts_tac)
      | (refine awaitTaskVal_rel htr ?_ hh (d := .bind x) (d' := .bind y) ⟨rfl, rfl⟩ _; parts_tac)
      | (refine awaitTaskVal_rel htr ?_ hh (d := .captureExit x) (d' := .captureExit y)
          ⟨rfl, rfl⟩ _; parts_tac)
      | (refine awaitTaskVal_rel htr ?_ hh (d := .catchDefect _ x) (d' := .catchDefect _ y)
          ⟨rfl, rfl⟩ _; parts_tac)
      | (refine awaitTaskVal_rel htr ?_ hh (d := .lazyComplete _ x) (d' := .lazyComplete _ y)
          ⟨rfl, rfl⟩ _; parts_tac)
      | exact ⟨by simp [State.core], ⟨some (x, y), hh⟩, by simpa using ho.2.1, by simpa using ho.2.2⟩
      | (exfalso; simp_all; done))

end Flick.Bytecode
