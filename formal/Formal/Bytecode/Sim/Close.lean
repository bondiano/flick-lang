import Formal.Bytecode.Sim.Discard

/-!
# Owner closing and scheduling

Closing an owner touches owners, the heap and the finalizer log, which related
states share; its continuation then delivers, unwinds or discards on the
related stacks. The scheduler switches to the frames of the next fiber, which
related states hold in related form.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

variable {p : Program} {bp : BProgram}

theorem finishCloseResume_rel {s b : State} (ho : Outside p bp s b) {r r' : CloseResume}
    (hr : CloseRel p bp s.frames b.frames r r') :
    StateRel p bp (finishCloseResume s r) (finishCloseResume b r') := by
  have hcore : ∀ {s' b' : State}, b'.core = s'.core → s'.continuations = s.continuations →
      b'.continuations = b.continuations → s'.fibers = s.fibers → b'.fibers = b.fibers →
      Outside p bp s' b' := fun hc hk hk' hf hf' => ho.of_eq hc hk hk' hf hf'
  cases r <;> cases r' <;> (try exact hr.elim) <;> simp only [finishCloseResume]
  · obtain ⟨rfl, rfl, aw, rfl, rfl, hs⟩ := hr
    refine deliverToFrame_rel (aw := aw) ?_ ?_ _
    · exact hcore (by core_tac ho) rfl rfl rfl rfl
    · exact hs
  · obtain ⟨rfl, rfl, aw, hs⟩ := hr
    exact ⟨by core_tac ho, ⟨rfl, aw, hs⟩, by simpa using ho.2.1, by simpa using ho.2.2⟩
  · obtain ⟨rfl, rfl, hds, hres⟩ := hr
    exact ⟨by core_tac ho, ⟨rfl, hds, hres⟩, by simpa using ho.2.1, by simpa using ho.2.2⟩

theorem stepClosing_rel {s b : State} (ho : Outside p bp s b) {r r' : CloseResume}
    (hr : CloseRel p bp s.frames b.frames r r') (oid : OwnerId) (e : ExitPath)
    (pending : List FinalizerEntry) :
    StateRel p bp (stepClosing s oid e pending r).2 (stepClosing b oid e pending r').2 := by
  have hb := ho.eq
  have hcore : ∀ {s' b' : State}, b'.core = s'.core → s'.continuations = s.continuations →
      b'.continuations = b.continuations → s'.fibers = s.fibers → b'.fibers = b.fibers →
      Outside p bp s' b' := fun hc hk hk' hf hf' => ho.of_eq hc hk hk' hf hf'
  have hown : b.getOwner oid = s.getOwner oid := by rw [hb]; rfl
  have hheap : b.heap = s.heap := by rw [hb]
  have hlog : b.finalizerLog = s.finalizerLog := by rw [hb]
  have hclose : ∀ (o : OwnerRecord) (fins : List FinalizerEntry),
      StateRel p bp { s.setOwner o with mode := .closing oid e fins r }
        { b.setOwner o with mode := .closing oid e fins r' } := by
    intro o fins
    exact ⟨by core_tac ho, ⟨rfl, rfl, rfl, hr⟩, by simpa [State.setOwner] using ho.2.1,
      by simpa [State.setOwner] using ho.2.2⟩
  unfold stepClosing
  rw [hown]
  cases s.getOwner oid with
  | none => exact finishCloseResume_rel ho hr
  | some o =>
      simp only
      cases o.phase with
      | closed => exact finishCloseResume_rel ho hr
      | open_ => exact hclose _ _
      | closingHooks => cases o.hooks <;> exact hclose _ _
      | closingChildren => cases o.children <;> exact hclose _ _
      | finalizing =>
          cases pending with
          | cons fin rest =>
              simp only [hheap, hlog]
              exact ⟨by core_tac ho, ⟨rfl, rfl, rfl, hr⟩, by simpa using ho.2.1, by simpa using ho.2.2⟩
          | nil =>
              simp only [hheap]
              refine finishCloseResume_rel ?_ ?_
              · exact hcore (by core_tac ho) rfl rfl rfl rfl
              · exact hr

theorem stepScheduling_rel {s b : State} (ho : Outside p bp s b) {aw : Option (Local × Nat)}
    (hs : StackRel p bp aw s.frames b.frames) :
    StateRel p bp (stepScheduling s).2 (stepScheduling b).2 := by
  have hb := ho.eq
  have hcore : ∀ {s' b' : State}, b'.core = s'.core → s'.continuations = s.continuations →
      b'.continuations = b.continuations → s'.fibers = s.fibers → b'.fibers = b.fibers →
      Outside p bp s' b' := fun hc hk hk' hf hf' => ho.of_eq hc hk hk' hf hf'
  have hq : b.runQueue = s.runQueue := by rw [hb]
  have hfb := fibers_find ho.2.2
  unfold stepScheduling
  rw [hq]
  cases s.runQueue with
  | nil => exact halt_of ho _
  | cons fid restQ =>
      simp only
      have hfid := hfb fid
      cases hf1 : s.fibers.find? (fun fb => fb.id == fid) <;>
        cases hf2 : b.fibers.find? (fun fb => fb.id == fid) <;>
        simp only [hf1, hf2, OptRel] at hfid ⊢ <;> (try exact hfid.elim)
      · exact ⟨by core_tac ho, ⟨aw, hs⟩, by simpa using ho.2.1, by simpa using ho.2.2⟩
      · rename_i fb fb'
        obtain ⟨hfbeq, hfs⟩ := hfid
        have hact : b.activeFiber = s.activeFiber := by rw [hb]
        rw [hfbeq] at ⊢
        simp only [hact]
        refine ⟨by core_tac ho, ?_, ho.2.1, ho.2.2⟩
        cases fb.interruptPending && fb.maskDepth == 0 <;> simp only [ModeRel, Bool.false_eq_true,
          ite_false, ite_true]
        · exact hfs
        · exact ⟨trivial, none, hfs⟩

end Flick.Bytecode
