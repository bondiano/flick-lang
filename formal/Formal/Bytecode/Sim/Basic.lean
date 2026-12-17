import Formal.Bytecode.Sim.Prog

/-!
# Basic facts about the simulation relation

States agreeing outside frames, lookups in related continuation and fiber
lists, destinations, and frames whose locals change.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

theorem core_eq_iff {s b : State} : b.core = s.core ↔
    b = { s with frames := b.frames, mode := b.mode, continuations := b.continuations, fibers := b.fibers } := by
  cases s; cases b; simp [State.core]

/-- Both absent, or both present and related. -/
def OptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

theorem StateRel.intro {p : Program} {bp : BProgram} {s b : State} (hc : b.core = s.core)
    (hm : ModeRel p bp s.frames b.frames s.mode b.mode)
    (hk : ContsRel p bp s.continuations b.continuations) (hf : FibersRel p bp s.fibers b.fibers) :
    StateRel p bp s b := ⟨hc, hm, hk, hf⟩

theorem StateRel.halted {p : Program} {bp : BProgram} {s b : State} (hc : b.core = s.core)
    (hk : ContsRel p bp s.continuations b.continuations) (hf : FibersRel p bp s.fibers b.fibers)
    (o : Outcome) : StateRel p bp (s.halt o) (b.halt o) :=
  ⟨by simp [State.halt, State.core] at hc ⊢; exact hc, by simp [State.halt, ModeRel], hk, hf⟩

/-! ## Continuations and fibers -/

theorem conts_find {p : Program} {bp : BProgram} {cs cs' : List (ContId × ContState)}
    (h : ContsRel p bp cs cs') (cid : ContId) :
    OptRel (ContRel p bp) ((cs.find? fun q => q.1 == cid).map Prod.snd)
      ((cs'.find? fun q => q.1 == cid).map Prod.snd) := by
  induction h with
  | nil => trivial
  | @cons a b _ _ hab _ ih =>
      obtain ⟨hk, hst⟩ := hab
      by_cases hc : a.1 = cid
      · have hc' : b.1 = cid := hk ▸ hc
        simp [hc, hc', OptRel, hst]
      · have hb : (a.1 == cid) = false := by simp [hc]
        have hb' : (b.1 == cid) = false := by simp [← hk, hc]
        simp only [List.find?_cons, hb, hb']
        exact ih

theorem getCont_rel {p : Program} {bp : BProgram} {s b : State}
    (h : ContsRel p bp s.continuations b.continuations) (cid : ContId) :
    OptRel (ContRel p bp) (s.getCont cid) (b.getCont cid) :=
  conts_find h cid

theorem conts_filter {p : Program} {bp : BProgram} {cs cs' : List (ContId × ContState)}
    (h : ContsRel p bp cs cs') (cid : ContId) :
    ContsRel p bp (cs.filter fun q => q.1 != cid) (cs'.filter fun q => q.1 != cid) := by
  induction h with
  | nil => exact .nil
  | @cons a b _ _ hab _ ih =>
      have hk := hab.1
      by_cases hc : a.1 = cid
      · have hc' : b.1 = cid := hk ▸ hc
        simpa [List.filter_cons, hc, hc'] using ih
      · have hc' : ¬ b.1 = cid := hk ▸ hc
        simp only [List.filter_cons, hc, hc', bne_iff_ne, ne_eq, not_false_eq_true, ite_true]
        exact All2.cons hab ih

theorem setCont_rel {p : Program} {bp : BProgram} {s b : State}
    (h : ContsRel p bp s.continuations b.continuations) (cid : ContId) {st st' : ContState}
    (hst : ContRel p bp st st') :
    ContsRel p bp (s.setCont cid st).continuations (b.setCont cid st').continuations :=
  All2.cons ⟨rfl, hst⟩ (conts_filter h cid)

theorem fibers_find {p : Program} {bp : BProgram} {fs fs' : List FiberState}
    (h : FibersRel p bp fs fs') (fid : FiberId) :
    OptRel (FiberRel p bp) (fs.find? fun fb => fb.id == fid) (fs'.find? fun fb => fb.id == fid) := by
  induction h with
  | nil => trivial
  | @cons a b _ _ hab _ ih =>
      have hid : b.id = a.id := by rw [hab.1]
      by_cases hc : a.id = fid
      · simp [hc, hid, OptRel, hab]
      · have hb : (a.id == fid) = false := by simp [hc]
        have hb' : (b.id == fid) = false := by simp [hid, hc]
        simp only [List.find?_cons, hb, hb']
        exact ih

theorem fibers_interrupt {p : Program} {bp : BProgram} {fs fs' : List FiberState}
    (h : FibersRel p bp fs fs') (fid : FiberId) :
    FibersRel p bp
      (fs.map fun fb => if fb.id == fid then { fb with interruptPending := true } else fb)
      (fs'.map fun fb => if fb.id == fid then { fb with interruptPending := true } else fb) := by
  induction h with
  | nil => exact .nil
  | @cons a b _ _ hab _ ih =>
      refine All2.cons ⟨?_, ?_⟩ ih
      · rw [hab.1]; by_cases hc : a.id = fid <;> simp [hc]
      · have hid : b.id = a.id := by rw [hab.1]
        by_cases hc : a.id = fid <;> simp [hc, hid, hab.2]

/-! ## Destinations -/

theorem destRel_none {d d' : Dest} (h : DestRel d d' none) : d' = d ∧ d.binding = none := by
  obtain ⟨hb, rfl⟩ := h
  refine ⟨?_, hb⟩
  cases d <;> simp_all [Dest.binding, Dest.rebind]

/-! ## Frames with changed locals -/

theorem CodePart.locals {p : Program} {bp : BProgram} {T : Tokens} {f g : Frame}
    (h : CodePart p bp T f g) (fl gl : List (Local × Val)) :
    CodePart p bp T { f with locals := fl } { g with locals := gl } := h

theorem LocalsRel.vals {T : Tokens} {fl gl : List (Local × Val)} (h : LocalsRel T fl gl) :
    gl.map Prod.snd = fl.map Prod.snd := h.2.2.symm

end Flick.Bytecode
